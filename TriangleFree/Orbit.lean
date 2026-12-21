-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CycleOdd

@[expose] public section

/-!
Follow a turn and then a wire. The first return closes the trace.
If a left port ever coincided with a right port, following the two
ends of the intervening segment towards each other would eventually
give a fixed point of the turn pairing or of the wire pairing.
-/

namespace TriangleFree.Search

variable {P : Type*}

private theorem first_return [Fintype P] (L : ℕ → P)
    (cancel : ∀ i j, L (i+1) = L (j+1) → L i = L j) :
    ∃ k, 0 < k ∧ L k = L 0 ∧ Function.Injective (fun i : Fin k => L i.val) := by
  classical
  have shift (i j : ℕ) (lt : i < j) (eq : L i = L j) : L (j-i) = L 0 := by
    induction i generalizing j with
    | zero => simpa using eq.symm
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => simpa only [Nat.succ_sub_succ_eq_sub] using ih j (by omega) (cancel i j eq)
  have ex : ∃ k, 0 < k ∧ L k = L 0 := by
    by_contra no
    have inj : Function.Injective (fun i : Fin (Fintype.card P + 1) => L i.val) := by
      intro i j eq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (no ⟨_,Nat.sub_pos_of_lt h,shift _ _ h eq⟩).elim
      · exact h
      · exact (no ⟨_,Nat.sub_pos_of_lt h,shift _ _ h eq.symm⟩).elim
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at le
    omega
  obtain ⟨pos,eq⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,pos,eq,?_⟩
  intro i j same
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have := Nat.find_min' ex ⟨Nat.sub_pos_of_lt h,shift _ _ h same⟩
    omega
  · exact h
  · have := Nat.find_min' ex ⟨Nat.sub_pos_of_lt h,shift _ _ h same.symm⟩
    omega

private theorem orbit_separate (L D : ℕ → P) (mate : P → P)
    (inv : Function.Involutive mate)
    (wire : ∀ i, L (i+1) = mate (D i))
    (different : ∀ i, L i ≠ D i) (free : ∀ i, mate (D i) ≠ D i)
    (swap : ∀ i j, L i = D j → L j = D i) : ∀ i j, L i ≠ D j := by
  have gap (d : ℕ) (i : ℕ) : L i ≠ D (i+d) := by
    induction d using Nat.strong_induction_on generalizing i with
    | ind d ih =>
      intro e
      have back := swap _ _ e
      match d with
      | 0 => exact different i e
      | 1 => exact free i ((wire i).symm.trans back)
      | d+2 =>
        apply ih d (by omega) (i+1)
        rw [wire, ← back, show i+(d+2) = i+1+d+1 by omega, wire, inv]
  intro i j eq
  rcases le_total i j with h | h
  · exact gap (j-i) i (by rwa [Nat.add_sub_of_le h])
  · exact gap (i-j) j (by rw [Nat.add_sub_of_le h]; exact swap _ _ eq)

/-- The two ports of T in each represented component form an actual
turn. Starting at the specified port, the alternating orbit is a
cycle of distinct components, including the possible one-visit case. -/
theorem trace_of_pairs [Fintype P] [DecidableEq P]
    {R : P → P → Prop} {mate : P → P} {T : Finset P} {r : P}
    (hr : r ∈ T) (inv : Function.Involutive mate)
    (closed : ∀ p ∈ T, mate p ∈ T) (free : ∀ p ∈ T, mate p ≠ p)
    (sym : ∀ p q, R p q → R q p)
    (paired : ∀ p ∈ T, ∃ q ∈ T, p ≠ q ∧ R p q)
    (uniq : ∀ p ∈ T, ∀ q ∈ T, ∀ u ∈ T, Relation.EqvGen R p q →
      Relation.EqvGen R p u → p ≠ q → p ≠ u → q = u) :
    ∃ (k : ℕ) (C : CycleOdd.Trace mate k), (∃ i, i.val = 0 ∧ C.left i = r) ∧
      (∀ i, C.left i ∈ T ∧ C.right i ∈ T ∧ R (C.left i) (C.right i)) ∧
      ∀ i j, Relation.EqvGen R (C.left i) (C.left j) → i = j := by
  let turn (p : P) := if hp : p ∈ T then Classical.choose (paired p hp) else p
  have partner (p : P) (hp : p ∈ T) : turn p ∈ T ∧ p ≠ turn p ∧ R p (turn p) := by
    simp only [turn, dite_eq_left hp]
    exact Classical.choose_spec (paired p hp)
  have reverseTurn (p : P) (hp : p ∈ T) : turn (turn p) = p := by
    obtain ⟨ht,ne,e⟩ := partner p hp
    obtain ⟨hu,ne',e'⟩ := partner _ ht
    exact uniq _ ht _ hu _ hp (.rel _ _ e') (.rel _ _ (sym _ _ e)) ne' ne.symm
  let L (i : ℕ) := (mate ∘ turn)^[i] r
  let D (i : ℕ) := turn (L i)
  have wire (i : ℕ) : L (i+1) = mate (D i) := by
    simp only [L,D,Function.iterate_succ_apply', Function.comp_apply]
  have left (i : ℕ) : L i ∈ T := by
    induction i with
    | zero => exact hr
    | succ i ih => rw [wire]; exact closed _ (partner _ ih).1
  have right (i : ℕ) : D i ∈ T := (partner _ (left i)).1
  have back (i : ℕ) : turn (D i) = L i := reverseTurn _ (left i)
  have cancel (i j) (eq : D i = D j) : L i = L j :=
    (back i).symm.trans ((congrArg turn eq).trans (back j))
  obtain ⟨k,hk,ret,inj⟩ := first_return L (fun i j h => by
    rw [wire,wire] at h
    exact cancel i j (inv.injective h))
  have apart := orbit_separate L D mate inv wire
    (fun i => (partner _ (left i)).2.1) (fun i => free _ (right i))
    (fun i j h => (back j).symm.trans (congrArg turn h.symm))
  have cyc (i : Fin k) : mate (D i.val) = L (CycleOdd.next i).val := by
    rw [← wire]
    unfold CycleOdd.next
    split
    · rfl
    · rw [show i.val + 1 = k by omega]
      exact ret
  let C : CycleOdd.Trace mate k :=
    { left := fun i => L i.val
      right := fun i => D i.val
      left_inj := inj
      right_inj := fun i j h => inj (cancel _ _ h)
      separate := fun i j => apart _ _
      wire := cyc }
  refine ⟨k,C,⟨⟨0,hk⟩,rfl,rfl⟩,fun i =>
    ⟨left _,right _,(partner _ (left i.val)).2.2⟩,?_⟩
  intro i j conn
  by_contra ne
  have other := uniq _ (left i.val) _ (left j.val) _ (right i.val) conn
    (.rel _ _ (partner _ (left i.val)).2.2) (fun h => ne (inj h))
    (partner _ (left i.val)).2.1
  exact apart _ _ other

end TriangleFree.Search

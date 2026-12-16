-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Shifts

@[expose] public section

/-!
The local graph used in the search for the laminar dual. Its edges are turns
from a *fixed* maximizing word. The components do not depend on this word.
The pairing theorem asserts only that each pair can be flipped from the
reference, not that an arbitrary subcollection can be flipped together.
-/

namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}
  {X Y Z : Word m} {i j : Fin m}

/-- A local edge at the word X, intended to be used with a proof of MaxWord at X. -/
def Turn (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) (i j : Fin m) : Prop :=
  i ≠ j ∧ MaxWord S F (flip X i j)

def Changes (X Y : Word m) : Finset (Fin m) := Finset.univ.filter fun k => X k ≠ Y k

@[simp] theorem mem_changes (X Y : Word m) (k : Fin m) :
    k ∈ Changes X Y ↔ X k ≠ Y k := by simp [Changes]

theorem card_changes (X Y : Word m) : (Changes X Y).card = dist X Y := by
  simpa [Changes, dist] using
    (Finset.sum_boole (R := ℕ) (fun k => X k ≠ Y k) Finset.univ).symm

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem turn_symm (h : Turn S F X i j) : Turn S F X j i := by
  have he : flip X j i = flip X i j := by funext k; simp [flip, or_comm]
  exact ⟨h.1.symm, he.symm ▸ h.2⟩

/-- An exchange of maximizers is again maximizing on both sides. -/
theorem tight_exchange (h : Exchange S F) (hx : MaxWord S F X) (hy : MaxWord S F Y)
    (hi : X i ≠ Y i) : ∃ j, X j ≠ Y j ∧ Turn S F X i j ∧ Turn S F Y i j := by
  obtain ⟨j, hji, hj, ha, hb⟩ := max_exchange h hx hy hi
  exact ⟨j, hj, ⟨hji.symm, ha⟩, hji.symm, hb⟩

/-- An explicit finite partition into disjoint two-element sets. -/
inductive Paired (R : Fin m → Fin m → Prop) : Finset (Fin m) → Prop
  | empty : Paired R ∅
  | add {i j : Fin m} {A : Finset (Fin m)} (ne : i ≠ j) (hi : i ∉ A) (hj : j ∉ A)
      (edge : R i j) (tail : Paired R A) : Paired R (insert i (insert j A))

theorem changes_delete_pair (hi : X i ≠ Y i) (hj : X j ≠ Y j) :
    i ∉ Changes X (flip Y i j) ∧ j ∉ Changes X (flip Y i j) ∧
    Changes X Y = insert i (insert j (Changes X (flip Y i j))) := by
  refine ⟨by simp [flip, hi], by simp [flip, hj], ?_⟩
  ext k
  by_cases hki : k = i
  · subst k; simp [hi]
  by_cases hkj : k = j
  · subst k; simp [hj]
  simp [flip, hki, hkj]

theorem changes_symm (X Y : Word m) : Changes X Y = Changes Y X := by
  ext k
  simp [ne_comm]

theorem changes_decrease (hi : X i ≠ Y i) (hj : X j ≠ Y j) :
    Changes X (flip Y i j) ⊂ Changes X Y := by
  obtain ⟨hn, _, he⟩ := changes_delete_pair hi hj
  rw [he]
  refine ⟨(Finset.subset_insert _ _).trans (Finset.subset_insert _ _), ?_⟩
  exact fun hs => hn (hs (Finset.mem_insert_self _ _))

/-- Keep X fixed while repeatedly moving Y towards X. -/
theorem tight_turn_decomposition (h : Exchange S F) (hx : MaxWord S F X)
    (hy : MaxWord S F Y) : Paired (Turn S F X) (Changes X Y) := by
  generalize he : Changes X Y = A
  induction A using Finset.strongInductionOn generalizing Y with
  | _ A ih =>
    subst A
    by_cases h0 : Changes X Y = ∅
    · rw [h0]; exact .empty
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    rw [mem_changes] at hi
    obtain ⟨j, hj, ht, ht'⟩ := tight_exchange h hx hy hi
    obtain ⟨hn, hn', he⟩ := changes_delete_pair hi hj
    rw [he]
    exact .add ht.1 hn hn' ht (ih _ (changes_decrease hi hj) ht'.2 rfl)

/-- A cut of the argument set which no turn crosses. -/
def TurnClosed (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) (C : Finset (Fin m)) : Prop :=
  ∀ i j, Turn S F X i j → (i ∈ C ↔ j ∈ C)

theorem Paired.even_inter {R : Fin m → Fin m → Prop} {A C : Finset (Fin m)}
    (p : Paired R A) (hc : ∀ i j, R i j → (i ∈ C ↔ j ∈ C)) : Even (A ∩ C).card := by
  induction p with
  | empty => simp
  | @add i j B ne hi hj edge _ ih =>
    by_cases hci : i ∈ C
    · have hcj := (hc _ _ edge).mp hci
      rw [Finset.insert_inter_of_mem hci, Finset.insert_inter_of_mem hcj,
        Finset.card_insert_of_notMem (by simp [ne, hi]),
        Finset.card_insert_of_notMem (by simp [hj])]
      simpa only [Nat.even_add_one, not_not] using ih
    · have hcj := mt (hc _ _ edge).mpr hci
      rw [Finset.insert_inter_of_notMem hci, Finset.insert_inter_of_notMem hcj]
      exact ih

theorem tight_even_inter {C : Finset (Fin m)} (h : Exchange S F) (hx : MaxWord S F X)
    (hy : MaxWord S F Y) (hc : TurnClosed S F X C) : Even (Changes X Y ∩ C).card :=
  (tight_turn_decomposition h hx hy).even_inter hc

/-- Even sets cannot differ in just one position. -/
private theorem mem_of_even_except {A B : Finset (Fin m)}
    (ha : Even A.card) (hb : Even B.card) (hi : i ∈ A)
    (hs : ∀ k, k ≠ i → (k ∈ A ↔ k ∈ B)) : i ∈ B := by
  by_contra hn
  have he : A = insert i B := by
    ext k
    by_cases hk : k = i
    · subst k; simp [hi]
    simp [hk, hs k hk]
  rw [he, Finset.card_insert_of_notMem hn, Nat.even_add_one] at ha
  exact ha hb

private theorem turnClosed_forward {C : Finset (Fin m)} (h : Exchange S F)
    (hx : MaxWord S F X) (hy : MaxWord S F Y) (hc : TurnClosed S F X C)
    (t : Turn S F Y i j) (hi : i ∈ C) : j ∈ C := by
  by_contra hj
  have ha := tight_even_inter h hx hy hc
  have hb := tight_even_inter h hx t.2 hc
  have equiv (k : Fin m) (hk : k ≠ i) :
      k ∈ Changes X Y ∩ C ↔ k ∈ Changes X (flip Y i j) ∩ C := by
    by_cases he : k = j
    · subst k; simp [hj]
    simp [flip, hk, he]
  by_cases hd : X i = Y i
  · have hin : i ∈ Changes X (flip Y i j) ∩ C := by simp [hi, flip, hd]
    have := mem_of_even_except hb ha hin fun k hk => (equiv k hk).symm
    simp [hd] at this
  · have hin : i ∈ Changes X Y ∩ C := by simp [hd, hi]
    have := mem_of_even_except ha hb hin equiv
    simp [flip, hd] at this

theorem turnClosed_transfer {C : Finset (Fin m)} (h : Exchange S F) (hx : MaxWord S F X)
    (hy : MaxWord S F Y) (hc : TurnClosed S F X C) : TurnClosed S F Y C :=
  fun _ _ ht => ⟨turnClosed_forward h hx hy hc ht, turnClosed_forward h hx hy hc (turn_symm ht)⟩

/-- Connectedness in the undirected graph of turns. -/
def TurnComponent (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) :=
  Relation.EqvGen (Turn S F X)

noncomputable def turnBlock (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m)
    (i : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (TurnComponent S F X i)

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
@[simp] theorem mem_turnBlock (i j : Fin m) :
    j ∈ turnBlock S F X i ↔ TurnComponent S F X i j := by
  classical
  simp [turnBlock]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem turnBlock_closed (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) (i : Fin m) :
    TurnClosed S F X (turnBlock S F X i) := by
  intro j k ht
  rw [mem_turnBlock, mem_turnBlock]
  exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (.rel _ _ ht),
    fun h => Relation.EqvGen.trans _ _ _ h (.rel _ _ (turn_symm ht))⟩

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem turnBlock_self (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) (i : Fin m) :
    i ∈ turnBlock S F X i :=
  (mem_turnBlock i i).mpr (Relation.EqvGen.refl i)

theorem turn_component_of_turn (h : Exchange S F) (hx : MaxWord S F X) (hy : MaxWord S F Y)
    (t : Turn S F Y i j) : TurnComponent S F X i j :=
  (mem_turnBlock i j).mp ((turnClosed_transfer h hx hy (turnBlock_closed S F X i) i j t).mp
    (turnBlock_self S F X i))

theorem turn_component_transfer (h : Exchange S F) (hx : MaxWord S F X) (hy : MaxWord S F Y)
    (p : TurnComponent S F Y i j) : TurnComponent S F X i j := by
  unfold TurnComponent at *
  induction p with
  | rel i j t => exact turn_component_of_turn h hx hy t
  | refl i => exact .refl i
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem turn_component_eq (h : Exchange S F) (hx : MaxWord S F X) (hy : MaxWord S F Y) :
    TurnComponent S F X = TurnComponent S F Y := by
  funext i j
  exact propext ⟨turn_component_transfer h hy hx, turn_component_transfer h hx hy⟩

def splice (X Y : Word m) (C : Finset (Fin m)) : Word m :=
  fun i => if i ∈ C then Y i else X i

/-- Copy the restriction of Y to any union of components of the graph at X. -/
theorem max_splice {C : Finset (Fin m)} (h : Exchange S F) (hx : MaxWord S F X)
    (hy : MaxWord S F Y) (hc : TurnClosed S F X C) : MaxWord S F (splice X Y C) := by
  generalize he : Changes Y X ∩ C = A
  induction A using Finset.strongInductionOn generalizing X with
  | _ A ih =>
    subst A
    by_cases h0 : Changes Y X ∩ C = ∅
    · have heq : splice X Y C = X := by
        funext i
        by_cases hi : i ∈ C
        · have e : Y i = X i := by
            by_contra hn
            have hin : i ∈ Changes Y X ∩ C := Finset.mem_inter.mpr ⟨(mem_changes _ _ _).mpr hn, hi⟩
            rw [h0] at hin
            exact Finset.notMem_empty _ hin
          simp [splice, hi, e]
        · simp [splice, hi]
      rwa [heq]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    rw [Finset.mem_inter, mem_changes] at hi
    obtain ⟨j, hj, _, ht⟩ := tight_exchange h hy hx hi.1
    have hcj := (hc i j ht).mp hi.2
    have hsub : Changes Y (flip X i j) ∩ C ⊂ Changes Y X ∩ C := by
      refine ⟨fun k hk => ?_, fun hsub => ?_⟩
      · obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hk
        exact Finset.mem_inter.mpr ⟨(changes_decrease hi.1 hj).1 h₁, h₂⟩
      · have hk := hsub (Finset.mem_inter.mpr ⟨(mem_changes _ _ _).mpr hi.1, hi.2⟩)
        exact (changes_delete_pair hi.1 hj).1 (Finset.mem_inter.mp hk).1
    have em : splice X Y C = splice (flip X i j) Y C := by
      funext k
      by_cases hk : k ∈ C
      · simp [splice, hk]
      have hki : k ≠ i := fun e => hk (e.symm ▸ hi.2)
      have hkj : k ≠ j := fun e => hk (e.symm ▸ hcj)
      simp [splice, flip, hki, hkj]
    rw [em]
    exact ih _ hsub ht.2 (turnClosed_transfer h hx ht.2 hc) rfl

/-- The tight words form the product of their restrictions to turn components. -/
theorem max_components (h : Exchange S F) (hx : MaxWord S F X) (Z : Word m) :
    MaxWord S F Z ↔ ∀ i, ∃ Y, MaxWord S F Y ∧ fixed Z (turnBlock S F X i) Y := by
  refine ⟨fun hz i => ⟨Z, hz, fun _ _ => rfl⟩, ?_⟩
  intro good
  have aux (A : Finset (Fin m)) : ∃ U, MaxWord S F U ∧ fixed Z A U := by
    induction A using Finset.induction_on with
    | empty => exact ⟨X, hx, fun k hk => (Finset.notMem_empty _ hk).elim⟩
    | @insert i A _ ih =>
      obtain ⟨Y, hy, eY⟩ := good i
      obtain ⟨U, hu, eU⟩ := ih
      refine ⟨_, max_splice h hu hy (turnClosed_transfer h hx hu (turnBlock_closed S F X i)), ?_⟩
      intro k hk
      by_cases hk' : k ∈ turnBlock S F X i
      · simp [splice, hk', eY _ hk']
      rcases Finset.mem_insert.mp hk with rfl | hA
      · exact (hk' (turnBlock_self _ _ _ _)).elim
      simp [splice, hk', eU _ hA]
  obtain ⟨U, hu, eU⟩ := aux Finset.univ
  rwa [show Z = U from funext fun i => eU i (Finset.mem_univ _)]

end TriangleFree

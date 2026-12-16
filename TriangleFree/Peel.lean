-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Return
public import TriangleFree.Pivot

@[expose] public section

/-! Removing the common stem of a return. Extremize over all tight words
with the same other disagreements. A return to the same occurrence
would get shorter after a single switch. No simplicity is assumed. -/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {P : Type*} {mate : P → P} {ok ok' : P → Prop} {R R' : P → P → Prop}
    {p q x : P} {k d : ℕ}

/-- After switching p,q, a tail from x back to p can end at q instead.
If it hits the mate of q first, truncate it there. The final alternative
is needed for a one-turn tail starting at q. -/
theorem Leg.shorten (inv : Function.Involutive mate) (sym : ∀ a b, R a b → R b a) (edge : R p q)
    (keep : ∀ a b, R a b → ¬ R p a → ¬ R p b → R' a b)
    (pivot : ∀ a, R p a → a ≠ q → R' a q)
    (pres : ∀ b, ok b → b ≠ q → b ≠ mate q → ok' b)
    (leg : Leg mate ok R x p k) (pos : 0 < d)
    (pre : ∀ t j, Leg mate ok R x t j → Leg mate ok R p t (j+d))
    (least : ∀ l, Leg mate ok R p p l → k+d ≤ l) :
    x = q ∨ ∃ l t, l ≤ k ∧ (t = q ∨ t = mate q) ∧ Leg mate ok' R' x t l := by
  induction leg generalizing d with
  | @last a b e =>
    by_cases h : a = q
    · exact .inl h
    exact .inr ⟨1,q,le_rfl,.inl rfl,.last (pivot a (sym a b e) h)⟩
  | @cons a b z l e good tail ih =>
    have na : ¬ R z a := by
      intro h
      have := least _ (pre _ _ (.last (sym z a h)))
      have := tail.pos
      omega
    have nb : ¬ R z b := by
      intro h
      have := least _ (.cons h good tail)
      omega
    have first := keep a b e na nb
    right
    by_cases cut : b = mate q
    · exact ⟨1,b,by omega,.inr cut,.last first⟩
    have follow : ∀ t j, Leg mate ok R (mate b) t j → Leg mate ok R z t (j+(d+1)) := by
      intro t j sub
      rw [show j+(d+1) = j+1+d by omega]
      exact pre _ _ (.cons e good sub)
    rcases ih (d := d+1) edge keep pivot (by omega) follow (fun u w => by have := least u w; omega) with
      endpt | ⟨j,t,le,last,w⟩
    · exact ⟨1,b,by omega,.inr (by rw [← endpt,inv b]),.last first⟩
    exact ⟨j+1,t,by omega,last,.cons first (pres b good (fun eq => nb (eq.symm ▸ edge)) cut) w⟩

variable {n m : ℕ} {W : Wires n m} {A : Assignment n m}
    {r a b : Port n m} {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    {S : Domain n m} {G : Table n m 𝕂}

theorem count_other (h : ¬aligned W A a) :
    (faults W A).card = (otherFaults W A a).card + 2 := by
  have ne : a ≠ W.rev a := fun e => h (by unfold aligned; rw [← e])
  have mem : a ∈ faults W A := (mem_faults _ _ _).mpr h
  have sub : ({a,W.rev a} : Finset (Port n m)) ⊆ faults W A := by
    simp [Finset.insert_subset_iff, mem,reverse_fault.mpr mem]
  have sum := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_pair ne] at sum
  exact sum.symm

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem switch_targets (e : Link S G A a b) (bad : ¬aligned W A a) (good : aligned W A b)
    (free : W.rev b ≠ b) : otherFaults W (Sw A a b) (W.rev b) = otherFaults W A a := by
  rw [otherFaults_mate, otherFaults, sw_faults e bad good free]
  unfold otherFaults
  ext x
  have hn : b ∉ faults W A := fun h => (mem_faults _ _ _).mp h good
  have hn' : W.rev b ∉ faults W A := mt reverse_fault.mp hn
  by_cases h : x ∈ ({b,W.rev b} : Finset (Port n m))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [hn,hn']
  rw [Finset.mem_sdiff,Finset.mem_union,or_iff_left h,and_iff_left h]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem switch_aligned (e : Link S G A a b) (bad : ¬aligned W A a)
    (x : Port n m) (ok : aligned W A x) (hb : x ≠ b) (hm : x ≠ W.rev b) :
    aligned W (Sw A a b) x := by
  have n : x ≠ a := fun eq => bad (eq ▸ ok)
  have n' : x ≠ W.rev a := fun eq => bad ((aligned_mate W A a).mp (eq ▸ ok))
  have h := sw_outside (W := W) e n n' hb hm
  rw [mem_faults,mem_faults,not_iff_not] at h
  exact h.mpr ok

/-- Minimize the number of turns among returns with the same target wires.
Only the root may move. At a minimum a return must end at the opposite
occurrence of its root. If the first turn meets a free position, it
would remove the root outright, contradicting minimum disagreement. -/
theorem return_opposite (h : ∀ v, Exchange (S v) (G v))
    (top : ∀ v, MaxWord (S v) (G v) (A v))
    (few : ∀ Y, (∀ v, MaxWord (S v) (G v) (Y v)) →
      (faults W A).card ≤ (faults W Y).card)
    (bad : ¬aligned W A a) (leg : Leg W.rev (aligned W A) (Link S G A) a a k)
    (short : ∀ j, ReturnAt W S G (otherFaults W A a) j → k ≤ j) : False := by
  cases leg with
  | last e => exact e.ne rfl
  | @cons _ q _ l e good tail =>
    have new := sw_peak top e
    have free : W.rev q ≠ q := by
      intro fix
      exact (Finset.card_lt_card (sw_free_decrease e bad good fix)).not_ge (few _ new)
    have next : ¬aligned W (Sw A a q) (W.rev q) :=
      fun ok => sw_bad e bad good free ((aligned_mate _ _ _).mp ok)
    have least (j) (w : Leg W.rev (aligned W A) (Link S G A) a a j) : l + 1 ≤ j :=
      short j ⟨A,a,a,top,bad,rfl,.inl rfl,w⟩
    obtain ⟨j,t,le,last,w⟩ := (Leg.shorten (R' := Link S G (Sw A a q))
      W.inv (fun _ _ f => f.symm) e (fun _ _ => sw_preserve h e)
      (fun _ => sw_pivot e) (switch_aligned e bad) tail (show 0 < 1 by omega)
      (fun _ _ f => .cons e good f) least).resolve_left free
    exact Nat.not_succ_le_self l ((short j ⟨_,_,_,new,next,switch_targets e bad good free,
      last.elim (fun eq => .inr (eq.trans (W.inv q).symm)) Or.inl, w⟩).trans le)

/-- A collision at a minimum-disagreement collection produces a closed
alternating walk with a single disagreement, keeping all other faults.
The prices do not change. -/
theorem closed_return (h : ∀ v, Exchange (S v) (G v))
    (top : ∀ v, MaxWord (S v) (G v) (A v))
    (few : ∀ Y, (∀ v, MaxWord (S v) (G v) (Y v)) →
      (faults W A).card ≤ (faults W Y).card)
    {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}
    (collision : (network W S G A r bad).Collision) :
    ∃ B a k, (∀ v, MaxWord (S v) (G v) (B v)) ∧ ¬aligned W B a ∧
      otherFaults W B a = otherFaults W A r ∧
      Leg W.rev (aligned W B) (Link S G B) a (W.rev a) k := by
  obtain ⟨l,⟨B,a,t,hB,ba,same,ends,w⟩,minimal⟩ := shortest_return top collision
  have card : (faults W B).card = (faults W A).card := by
    rw [count_other ba,same,count_other (a := r) (W := W) (A := A) bad]
  rcases ends with e | e
  · subst t
    rw [← same] at minimal
    exact (return_opposite h hB (fun Y hY => card.trans_le (few Y hY)) ba w minimal).elim
  · exact ⟨B,a,l,hB,ba,same,e ▸ w⟩

end TriangleFree.Search

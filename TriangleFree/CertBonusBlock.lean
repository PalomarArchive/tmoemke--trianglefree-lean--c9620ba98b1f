-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBonusClear

@[expose] public section

/-!
Prepending disjoint sites to a list of priced projections. The price
of a projected slot becomes a fee at the site, and the remaining prices
act directly on the old word. Each child inherits the height of its
parent plus this fee.
-/
namespace TriangleFree.Dual.Reorder
open TriangleFree.Search.Position.GateTrack (up)
open scoped Classical
noncomputable section

variable {m : ℕ} {B : List (ParitySite m)}
    {s : ParitySite m} {i : Fin m}

def block (B : List (ParitySite m)) (q : Prices ℝ m) : List (ParitySite m × ℝ) :=
  B.map fun s => (s,q s.i)

def outer (B : List (ParitySite m)) (q : Prices ℝ m) : Prices ℝ m :=
  fun i => if ∃ s ∈ B, i = s.i ∨ i = s.j then 0 else q i

theorem block_map (B : List (ParitySite m)) (q : Prices ℝ m) :
    (block B q).map Prod.fst = B := by simp [block,Function.comp_def]

theorem pathHeight_outside (q : Prices ℝ m) (J : List (ParitySite m × ℝ))
    (hi : ∀ s ∈ B, i ≠ s.i ∧ i ≠ s.j) :
    pathHeight (block B q ++ J) i = pathHeight J i := by
  induction B with
  | nil => rfl
  | cons s B ih =>
    have off := not_or.mpr (hi s List.mem_cons_self)
    change pathHeight ((s,q s.i) :: (block B q ++ J)) i = _
    rw [pathHeight,ite_eq_right off,up,ite_eq_right off,zero_add]
    exact ih fun t ht => hi t (List.mem_cons_of_mem _ ht)

theorem pathHeight_block (pair : B.Pairwise ParitySite.Apart)
    (q : Prices ℝ m) (J : List (ParitySite m × ℝ)) (hs : s ∈ B)
    (hi : i = s.i ∨ i = s.j) :
    pathHeight (block B q ++ J) i = q s.i + pathHeight J s.i := by
  induction B with
  | nil => simp at hs
  | cons t B ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp pair
    change pathHeight ((t,q t.i) :: (block B q ++ J)) i = _
    rcases List.mem_cons.mp hs with eq | hs
    · subst t
      rw [pathHeight,ite_eq_left hi,up,ite_eq_left hi,
        pathHeight_outside q J (fun u hu => ⟨(sep u hu).1,(sep u hu).2.1⟩)]
    have off : ¬(i = t.i ∨ i = t.j) := by
      obtain ⟨a,b,c,d⟩ := sep s hs
      rcases hi with rfl | rfl
      · exact not_or.mpr ⟨a.symm,c.symm⟩
      exact not_or.mpr ⟨b.symm,d.symm⟩
    rw [pathHeight,ite_eq_right off,up,ite_eq_right off,zero_add]
    exact ih tail hs

theorem outer_away (q : Prices ℝ m) (hi : ∀ s ∈ B, i ≠ s.i ∧ i ≠ s.j) :
    outer B q i = q i := by
  refine ite_eq_right ?_
  rintro ⟨t,ht,hit⟩
  exact not_or.mpr (hi t ht) hit

theorem outer_used (q : Prices ℝ m) (hs : s ∈ B) (hi : i = s.i ∨ i = s.j) :
    outer B q i = 0 := ite_eq_left ⟨s,hs,hi⟩

private theorem outer_pay (sep : ∀ t ∈ B, s.Apart t) (q : Prices ℝ m) (U : Word m) :
    pay (outer B q) (s.project U) =
      pay (outer (s :: B) q) U + q s.i * asScalar (s.project U s.i) := by
  have item (j : Fin m) : outer B q j * asScalar (s.project U j) =
      outer (s :: B) q j * asScalar (U j) +
      (if j = s.i then q s.i * asScalar (s.project U s.i) else 0) := by
    by_cases h : j = s.i
    · subst j
      rw [outer_away q (fun t ht => ⟨(sep t ht).1,(sep t ht).2.1⟩),
        outer_used q List.mem_cons_self (Or.inl rfl),zero_mul,zero_add,ite_eq_left rfl]
    by_cases e : j = s.j
    · subst j
      rw [s.erased,outer_used q List.mem_cons_self (Or.inr rfl),ite_eq_right h]
      simp [asScalar]
    have same : outer (s :: B) q j = outer B q j := by
      have eq : (∃ t ∈ s :: B, j = t.i ∨ j = t.j) ↔ ∃ t ∈ B, j = t.i ∨ j = t.j := by
        constructor
        · rintro ⟨t,ht,hit⟩
          rcases List.mem_cons.mp ht with rfl | ht
          · exact (not_or.mpr ⟨h,e⟩ hit).elim
          exact ⟨_,ht,hit⟩
        rintro ⟨t,ht,hit⟩
        exact ⟨_,List.mem_cons_of_mem _ ht,hit⟩
      simp only [outer,eq]
    rw [s.outside U h e,same,ite_eq_right h,add_zero]
  unfold pay
  rw [Finset.sum_congr rfl (fun j _ => item j),Finset.sum_add_distrib]
  simp

theorem total_block (pair : B.Pairwise ParitySite.Apart)
    (q : Prices ℝ m) (J : List (ParitySite m × ℝ)) (U : Word m) :
    total (block B q ++ J) U + pay (outer B q) U =
      total J (ParitySites.project B U) + pay q (ParitySites.project B U) := by
  induction B generalizing U with
  | nil =>
    have eq : outer [] q = q := funext fun _ => outer_away q (by simp)
    simp [block,eq,ParitySites.project]
  | cons s B ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp pair
    change total ((s,q s.i) :: (block B q ++ J)) U + _ = _
    rw [total,ParitySites.project,Function.comp_apply,← ih tail,outer_pay sep]
    abel

end
end TriangleFree.Dual.Reorder

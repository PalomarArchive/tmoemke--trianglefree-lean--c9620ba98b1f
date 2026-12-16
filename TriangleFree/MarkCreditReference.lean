-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCreditOffer

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X M N : Word m} {x : Word m × β}
    {K : G.Page}
variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
variable (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
include R l ev he hx px

theorem HubPlan.credit_inactive (idle : x.1 e = true ∨ P.routed T x.1 e = ∅) :
    P.credit T a b e x.1 = 0 := by
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  rw [R.old_credit l ev hx px he assign]
  apply sum_eq_zero
  intro K hk
  obtain ⟨ch,rfl⟩ := mem_charged.mp hk
  obtain ⟨_,mem,off,_⟩ := assign K ch
  rcases idle with on|empty
  · rw [off] at on
    contradiction
  exact (notMem_empty K (empty ▸ mem_routed.mpr ⟨ch,mem⟩)).elim

theorem HubPlan.credit_active (off : x.1 e = false) (pos : (P.routed T x.1 e).Nonempty) :
    P.credit T a b e x.1 = P.budget a b e - P.leafTax T a b e x.1 := by
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  have total := (R.old_active l ev hx px he off pos).2
  have dis : Disjoint (P.routed T x.1 e) (P.fan T x.1 e (G.edge e).1) := by
    refine disjoint_left.mpr fun K hk hu => ?_
    exact disjoint_left.mp (P.chords_disjoint_fan T x.1 e (G.edge e).1) (mem_routed.mp hk).1 hu
  rw [sum_union dis] at total
  rw [R.old_credit l ev hx px he assign,R.routed_charge l ev hx px he off assign,
    leafTax,fullTips,← R.equal_fans l ev hx px he off (G.links_edge e),inter_self]
  exact eq_sub_iff_add_eq.mpr total

theorem HubPlan.credit_old_nonneg : 0 ≤ P.credit T a b e x.1 := by
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  rw [R.old_credit l ev hx px he assign]
  refine sum_nonneg fun K hk => ?_
  obtain ⟨ch,rfl⟩ := mem_charged.mp hk
  exact (R.prices l ev he (mem_chords.mp ch).1 (assign K ch).2.1).2.1.le

theorem HubPlan.offer_protected {test : Word m → Prop} (N : Word m)
    (idle : x.1 e = true ∨ P.routed T x.1 e = ∅)
    (safe : ∀ X, test X → X e = true → P.fullTips T e X = ∅) :
    P.Offer T a b e x.1 N 0 test := by
  refine ⟨0,fun _ => 0,?_,?_,?_,?_⟩
  · intro X
    simp [value]
  · rw [R.credit_inactive l ev he hx px idle,add_zero]
  · exact (add_zero _).ge
  intro X h _
  rw [add_zero]
  exact R.credit_nonneg l ev he (fun on => Or.inr (safe X h on))

/-- If an old chord is common, only the cost of the old chord
allocation needs to be put on insertion of the tree edge. -/
theorem HubPlan.offer_common_chord {test : Word m → Prop} (off : x.1 e = false)
    (on : N e = true) (pos : (P.routed T x.1 e).Nonempty)
    (stay : ∀ X, test X → (P.routed T X e).Nonempty)
    (back : ∀ X, test X → P.Backed T e X)
    (few : ∀ X, test X → X e = false → P.fullTips T e X ⊆ P.fullTips T e x.1) :
    P.Offer T a b e x.1 N 0 test := by
  let c := P.credit T a b e x.1
  refine ⟨c,fun X => -c * bit (X e),WordLinear.scale _ (WordLinear.bitAt e),?_,?_,?_⟩
  · simp [c,off,bit]
  · simp [on,bit]
  intro X h room
  cases sel : X e
  · simp only [sel,bit,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero]
    have le : P.leafTax T a b e X ≤ P.leafTax T a b e x.1 := by
      refine sum_le_sum_of_subset_of_nonneg (few X h sel) fun K hk _ => ?_
      obtain ⟨mk,ek⟩ := fullTips_at hk
      exact (R.prices l ev he mk ek).2.1.le
    exact (R.credit_active l ev he hx px off pos).le.trans
      ((sub_le_sub_left le _).trans (R.credit_backed l ev he room sel (back X h)))
  simpa only [sel,bit,↓reduceIte,mul_one,add_neg_cancel] using
    R.credit_nonneg l ev he (X := X) (fun _ => Or.inl (stay X h))

end TriangleFree.Forest.Model

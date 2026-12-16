-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCreditReference

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X M N : Word m} {x : Word m × β}
    {K : G.Page}

/-- A fixed list of deductions from one budget. Each page has one
designated change. Distinct pages may be attached to a common trail. -/
noncomputable def pivotTax (P : Model G β) (a b : Fin n) (U : Finset G.Page)
    (s : G.Page → Fin m) (X : Word m) : ℚ :=
  ∑ K ∈ U, P.pagePrice a b K * bit (X (s K))

variable {U : Finset G.Page} {s : G.Page → Fin m} {test : Word m → Prop}

theorem pivotTax_linear : WordLinear (P.pivotTax a b U s) :=
  WordLinear.total U (fun K X => P.pagePrice a b K * bit (X (s K)))
    (fun K => WordLinear.scale _ (WordLinear.bitAt (s K)))

theorem pivotTax_zero (P : Model G β) (a b : Fin n)
    (off : ∀ K ∈ U, X (s K) = false) : P.pivotTax a b U s X = 0 := by
  exact sum_eq_zero fun K hk => by simp [off K hk,bit]

theorem pivotTax_all (P : Model G β) (a b : Fin n)
    (on : ∀ K ∈ U, X (s K) = true) :
    P.pivotTax a b U s X = ∑ K ∈ U, P.pagePrice a b K := by
  exact sum_congr rfl fun K hk => by simp [on K hk,bit]

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

theorem HubPlan.leaf_tax_pivots (pages : ∀ K ∈ U, K ∈ P.T ∧ e ∈ K.val)
    (hit : ∀ K ∈ P.fullTips T e X, K ∈ U ∧ X (s K) = true) :
    P.leafTax T a b e X ≤ P.pivotTax a b U s X := by
  have sub : P.fullTips T e X ⊆ U := fun K hk => (hit K hk).1
  unfold leafTax
  rw [← P.pivotTax_all a b (s := s) (fun K hk => (hit K hk).2)]
  apply sum_le_sum_of_subset_of_nonneg sub
  intro K hk _
  obtain ⟨mem,atK⟩ := pages K hk
  apply mul_nonneg (R.prices l ev he mem atK).2.1.le
  cases X (s K) <;> simp [bit]

/-- Every protected off-block receives one full budget before deductions.
This covers red removals and blue insertions with disappearing chords
using a single potential and opposite directions for the pivot changes. -/
theorem HubPlan.offer_pivots {amount : ℚ}
    (pages : ∀ K ∈ U, K ∈ P.T ∧ e ∈ K.val)
    (old : P.credit T a b e M =
      P.budget a b e * (1 - bit (M e)) - P.pivotTax a b U s M)
    (new : amount ≤ P.budget a b e * (1 - bit (N e)) - P.pivotTax a b U s N)
    (back : ∀ X, test X → P.Backed T e X)
    (hit : ∀ X, test X → ∀ K ∈ P.fullTips T e X, K ∈ U ∧ X (s K) = true) :
    P.Offer T a b e M N amount test := by
  let Q := P.budget a b e
  let F : Word m → ℚ := fun X => -Q * bit (X e) - P.pivotTax a b U s X
  have eq (X) : Q + F X = P.budget a b e * (1 - bit (X e)) - P.pivotTax a b U s X := by
    unfold F Q
    ring
  refine ⟨Q,F,(WordLinear.scale _ (WordLinear.bitAt e)).sub pivotTax_linear,
    old.trans (eq M).symm,new.trans_eq (eq N).symm,?_⟩
  intro X hx room
  rw [eq]
  exact (sub_le_sub_left (R.leaf_tax_pivots l ev he pages (hit X hx)) _).trans
    (R.credit_floor l ev he room (back X hx))

variable (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
include hx px

theorem HubPlan.offer_red {amount : ℚ} (on : x.1 e = true) (off : N e = false)
    (pages : ∀ K ∈ U, K ∈ P.T ∧ e ∈ K.val)
    (red : ∀ K ∈ U, x.1 (s K) = false) (blue : ∀ K ∈ U, N (s K) = true)
    (cap : amount + ∑ K ∈ U, P.pagePrice a b K ≤ P.budget a b e)
    (back : ∀ X, test X → P.Backed T e X)
    (hit : ∀ X, test X → ∀ K ∈ P.fullTips T e X, K ∈ U ∧ X (s K) = true) :
    P.Offer T a b e x.1 N amount test := by
  apply R.offer_pivots l ev he pages _ _ back hit
  · rw [R.credit_inactive l ev he hx px (.inl on),P.pivotTax_zero a b red]
    simp [bit,on]
  rw [P.pivotTax_all a b blue]
  simpa [bit,off] using (le_sub_iff_add_le.mpr cap)

theorem HubPlan.offer_blue (off : x.1 e = false) (on : N e = true)
    (pos : (P.routed T x.1 e).Nonempty)
    (old : ∀ K ∈ P.fullTips T e x.1, x.1 (s K) = true)
    (gone : ∀ K ∈ P.fullTips T e x.1, N (s K) = false)
    (back : ∀ X, test X → P.Backed T e X)
    (hit : ∀ X, test X → ∀ K ∈ P.fullTips T e X,
      K ∈ P.fullTips T e x.1 ∧ X (s K) = true) :
    P.Offer T a b e x.1 N 0 test := by
  apply R.offer_pivots l ev he (fun _ hk => fullTips_at hk) _ _ back hit
  · rw [R.credit_active l ev he hx px off pos,P.pivotTax_all a b old]
    simp [bit,off,leafTax]
  rw [P.pivotTax_zero a b gone]
  simp [bit,on]

end TriangleFree.Forest.Model

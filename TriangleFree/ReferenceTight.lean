-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReferenceBound
public import TriangleFree.ReferencePay

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {x : Word m × β} {pay : G.Page → Fin m}

/-- A strict improvement at one book, keeping both parities and all
individual tip loads, survives every aggregation and contradicts optimality. -/
theorem HubPlan.reference_upper (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (assign : P.Allocates T x.1 pay) (he : e ∈ P.treeEdges T)
    (p : Bool) (U V : Finset G.Page) (fit : P.BookFits T x.1 e p U V) :
    P.budget a b e / 2 * (((P.routed T x.1 e).card : ℚ) - bit (x.1 e)) +
      P.bookValue T own a b e p U V - P.oldSpokes T own x.1 e ≤
        ∑ K ∈ P.charged T x.1 pay e, P.pagePrice a b K := by
  by_contra! h
  have pick (i) (hi : i ∈ P.treeEdges T) : ∃ t A B, P.BookFits T x.1 i t A B ∧
      (∑ K ∈ P.charged T x.1 pay i, P.pagePrice a b K) ≤
        P.budget a b i / 2 * (((P.routed T x.1 i).card : ℚ) - bit (x.1 i)) +
          P.bookValue T own a b i t A B - P.oldSpokes T own x.1 i ∧
      (i = e → t = p ∧ A = U ∧ B = V) := by
    by_cases ie : i = e
    · subst i
      exact ⟨p,U,V,fit,h.le,fun _ => ⟨rfl,rfl,rfl⟩⟩
    obtain ⟨t,A,B,hf,le⟩ := R.select_book l ev (optimal_cap hx) (optimal_avoid hx T) assign hi
    exact ⟨t,A,B,hf,le,fun eq => (ie eq).elim⟩
  choose! t A B prop using pick
  have upper := R.reference_bound l ev hx px t A B (fun i hi => (prop i hi).1)
  have strict := sum_lt_sum (s := P.treeEdges T)
    (fun i hi => (prop i hi).2.1) (by
      obtain ⟨ht,ha,hb⟩ := (prop e he).2.2 rfl
      exact ⟨e,he,by rw [ht,ha,hb]; exact h⟩)
  have tree (i) (hi : i ∈ P.treeEdges T) : (P.w i - P.half T own i) * bit (x.1 i) =
      P.budget a b i / 2 * bit (x.1 i) := by
    rw [R.tree_weight l ev (G.links_edge i) hi,half]
    ring
  have chord := fun K (hk : K ∈ P.chords T x.1) =>
    R.chord_balance l ev (P.chordOf_spec l hk).1 (mem_chords.mp hk).1
  rw [sum_congr rfl tree,sum_congr rfl chord,sum_sub_distrib] at upper
  rw [assign.charged_sum] at strict
  simp only [mul_sub,sum_sub_distrib,sum_add_distrib] at strict
  rw [P.routed_sum T x.1 (fun i => P.budget a b i / 2)] at strict
  linarith only [strict,upper]

theorem HubPlan.tight (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (assign : P.Allocates T x.1 pay) (he : e ∈ P.treeEdges T) :
    ∃ p U V, P.BookFits T x.1 e p U V ∧
      P.budget a b e / 2 * (((P.routed T x.1 e).card : ℚ) - bit (x.1 e)) +
        P.bookValue T own a b e p U V - P.oldSpokes T own x.1 e =
          ∑ K ∈ P.charged T x.1 pay e, P.pagePrice a b K := by
  obtain ⟨p,U,V,hf,le⟩ := R.select_book l ev (optimal_cap hx) (optimal_avoid hx T) assign he
  exact ⟨p,U,V,hf,le_antisymm (R.reference_upper l ev hx px assign he p U V hf) le⟩

theorem HubPlan.present (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (on : x.1 e = true) : (P.routed T x.1 e).card ≤ 1 := by
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  have emp : P.charged T x.1 pay e = ∅ := by
    refine eq_empty_of_forall_notMem fun K hk => ?_
    obtain ⟨h,eq⟩ := mem_charged.mp hk
    have off := (assign K h).2.2.1
    rw [eq,on] at off
    contradiction
  apply R.present_card l ev (optimal_cap hx) (optimal_avoid hx T) he on
  simpa only [emp,sum_empty] using R.reference_upper l ev hx px assign he

end TriangleFree.Forest.Model

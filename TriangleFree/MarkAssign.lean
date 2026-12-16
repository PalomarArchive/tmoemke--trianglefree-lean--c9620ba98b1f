-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkAssignBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f c : Fin m} {K : G.Page} {M N : Word m}
    {pay : G.Page → Fin m}

/-- The stronger mark condition is automatic for any thin allocation.
No coordination between the choices at different pages is needed. -/
theorem Allocates.visible (alloc : P.Allocates T N pay) (l : P.Laws)
    (cap : ∀ i, G.degree M i ≤ 2) : P.VisiblePay T M N pay := by
  constructor
  · intro K vis on
    obtain ⟨w,u,v,e,f,H,he,hf⟩ := (P.chordOf_spec l vis.1).1
    have mem : K ∈ P.chords T N :=
      mem_chords.mpr ⟨(mem_chords.mp vis.1).1,w,u,v,_,e,f,H,he,hf,on⟩
    obtain ⟨hit,inside,off,_⟩ := alloc K mem
    exact ⟨hit,inside,off⟩
  intro K w u v c e f H vis he hf on eq marked
  have mem : K ∈ P.chords T N :=
    mem_chords.mpr ⟨(mem_chords.mp vis.1).1,w,u,v,c,e,f,H,he,hf,on⟩
  obtain ⟨_,_,off,thin⟩ := alloc K mem
  rw [eq] at off thin
  cases other : N f
  · have oldE : M e = true := (Bool.or_eq_true_iff.mp (vis.2 e H.swap.mem)).resolve_right
      (Bool.eq_false_iff.mp off)
    have oldF : M f = true := (Bool.or_eq_true_iff.mp (vis.2 f H.turn.mem)).resolve_right
      (Bool.eq_false_iff.mp other)
    rw [H.fan_union_eq he hf cap oldE oldF] at marked
    exact (Nat.not_lt_of_ge (thin _ _ H.F) marked).elim
  rfl

theorem HubPlan.sight_allocate (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hm : G.Feasible M) (hn : G.Feasible N) :
    ∃ pay : G.Page → Fin m, P.Allocates T N pay ∧ P.VisiblePay T M N pay := by
  obtain ⟨pay,alloc⟩ := R.allocate l ev hn.1
    (fun K _ => ((G.feasible_iff_avoids _).mp hn).2 K (mem_univ _))
  exact ⟨pay,alloc,alloc.visible l hm.1⟩

theorem HubPlan.sight_assign (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hm : G.Feasible M) (hn : G.Feasible N) :
    ∃ pay : G.Page → Fin m, P.VisiblePay T M N pay := by
  obtain ⟨pay,_,visible⟩ := R.sight_allocate l ev hm hn
  exact ⟨pay,visible⟩

end TriangleFree.Forest.Model

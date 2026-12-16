-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveUndoPrices
public import TriangleFree.LiveHitLift

@[expose] public section

/-!
Each reactivated child has a maximizing zero witness at its own gate.
This holds independently of the simultaneous orientation chosen for
the current assignment.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {q : Port n m → ℝ} {A U : Assignment n m} {c f : Port n m → Bool}

include step

omit step in
theorem site_of_visit {v : Fin n} {i j : Fin m} {a : Fin k}
    (hl : T.C.left a = .inl (v,i)) (hr : T.C.right a = .inl (v,j)) :
    ∃ s ∈ T.sites X.A v, s.i = i ∧ s.j = j := by
  let t : T.AtVisit v := ⟨a,(i,j),hl,hr⟩
  obtain ⟨l,h⟩ := T.coords X.A v t
  exact ⟨T.site X.A v t,List.mem_map.mpr ⟨t,by simp,rfl⟩,
    congrArg Prod.snd (Sum.inl.inj (l.symm.trans hl)),
    congrArg Prod.snd (Sum.inl.inj (h.symm.trans hr))⟩

theorem site_of_used {v : Fin n} {i : Fin m} (used : ¬T.away (v,i)) :
    ∃ s ∈ T.sites X.A v, i = s.i ∨ i = s.j := by
  obtain ⟨a,u,w,hl,hr,pair⟩ := step.meets_trace used
  obtain ⟨s,hs,rfl,rfl⟩ := site_of_visit (X := X) (T := T) hl hr
  exact ⟨s,hs,pair⟩

theorem layer_zero (refs : X.References T Y q) (act : Active Y.L Y.S Y.G q A c)
    (witness : (Y.refresh act).Witnessed) :
    ∀ p : Port n m, X.L.marked p →
      ∃ V, MaxWord (X.S p.1) (X.layer T Y q p.1) V ∧ V p.2 = false := by
  rintro ⟨v,i⟩ mark
  by_cases away : T.away (v,i)
  · obtain ⟨V,top,off⟩ := witness (v,i) (step.old_mark_outside mark away)
    have best : MaxWord (Y.S v) (shift Y.G q v) (Y.B.f v V) := by
      rw [Y.B.dom]
      exact (((Y.refresh act).payment.fiber v).tight top).1
    obtain ⟨B,hB,e,_⟩ := step.layer_lift best
    have same : T.proj X.A v B i = B i := T.project_outside X.A (fun _ => B) _ away
    exact ⟨B,hB,by change B i = false; rw [← same,e]; exact off⟩
  obtain ⟨s,hs,eq⟩ := step.site_of_used away
  obtain ⟨V,top,_,turn⟩ := refs _ _ hs
  by_cases off : V i = false
  · exact ⟨V,top,off⟩
  exact ⟨_,turn.2,by change flip V s.i s.j i = false; simp [flip,eq,off]⟩

theorem reopen_witnessed (path : Y.LayerPath q) (act : Active Y.L Y.S Y.G q A c)
    (witness : (Y.refresh act).Witnessed) (zero : q r = 0)
    (old : Active X.L X.S X.G (X.p - Y.p + q) U f) :
    (X.refresh old).Witnessed := by
  have h := step.layer_zero (step.references_path path) act witness
  rw [step.reopen_score act.funds zero] at h
  exact (X.refresh old).witnessed_of_zero h

theorem reopen_paid (act : Active Y.L Y.S Y.G q A c) (zero : q r = 0)
    (old : Active X.L X.S X.G (X.p - Y.p + q) U f) :
    (X.refresh old).paid = (Y.refresh act).paid := by
  funext v Z
  rw [paid,paid,(X.refresh old).payment.full,(Y.refresh act).payment.full]
  change priced K X.H X.B.π X.B.fee v Z + priceScore (X.p - Y.p + q) v (X.B.f v Z) =
    priced K Y.H Y.B.π Y.B.fee v Z + priceScore q v (Y.B.f v Z)
  rw [step.raw,step.sites]
  change _ = _ + priceScore q v (T.proj X.A v (X.B.f v Z))
  rw [T.price_outside X.A q (step.hidden_zero act.funds zero)]
  simp only [priceScore,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_assoc]

end TriangleFree.Search.Position.Step

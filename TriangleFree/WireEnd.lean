-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireDecode
public import TriangleFree.WireDouble
public import TriangleFree.WireClose
public import TriangleFree.WireCompile

@[expose] public section

namespace TriangleFree.Wiring.Panel
variable {n m : ℕ} (D : Panel n) (G : Graph n m)

/-- Mirror, add both slack bundles and require degree two on both sides. -/
noncomputable def complete : Panel (n+n) := (D.doubled G).close

noncomputable def reference (M : Word m) (Z : D.State) : (D.complete G).State :=
  (D.doubled G).closeState (D.mirror G M Z)

theorem complete_read {M : Word m} {Z : D.State} (hm : G.Feasible M) (hz : D.Valid Z)
    (load : ∀ i, D.load Z i = G.degree M i) :
    (D.complete G).Valid (D.reference G M Z) ∧
    (D.complete G).score (D.reference G M Z) = D.score Z := by
  obtain ⟨valid,sat,score⟩ := D.mirror_valid G hm hz load
  exact ⟨(D.doubled G).close_valid valid sat,((D.doubled G).close_score _).trans score⟩

theorem complete_write {Y : (D.complete G).State} (hy : (D.complete G).Valid Y) :
    ∃ V : D.State, D.Valid V ∧ (∀ i, D.load V i ≤ 2) ∧ (D.complete G).score Y = D.score V := by
  obtain ⟨valid,sat,_⟩ := (D.doubled G).unclose_valid hy
  obtain ⟨V,hv,cap,eq⟩ := D.mirror_decode G valid sat
  exact ⟨V,hv,cap,((D.doubled G).unclose_score Y).trans eq⟩

end TriangleFree.Wiring.Panel

namespace TriangleFree.Graph
open Forest Stage Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {w : Vec m} {M : Word m}
    {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout G w}

theorem PricedForest.wire (f : G.PricedForest M w T) (hm : G.Feasible M)
    (p : BookPath (atGraph G w T) B r rep) :
    ∃ (D : Panel n) (Z : D.State) (L : D.Layout G w), Assembly (atGraph G w T) B r rep M () D Z L := by
  obtain ⟨cap,avoid⟩ := (G.feasible_iff_avoids M).mp hm
  refine p.assemble ⟨fun K _ => avoid K (Finset.mem_univ _),cap⟩ ?_
  change value w M + 0 = _
  rw [add_zero]
  exact f.1.symm

/-- Optimality holds on the actual closed network including all auxiliary
choices. A competitor need not have mirror symmetry. -/
theorem PricedForest.closed (f : G.PricedForest M w T) (hm : G.Feasible M)
    (h : Assembly (atGraph G w T) B r rep M () D Z L) :
    (D.complete G).Valid (D.reference G M Z) ∧
    (D.complete G).score (D.reference G M Z) = value w M ∧
    ∀ Y, (D.complete G).Valid Y →
      (D.complete G).score Y ≤ (D.complete G).score (D.reference G M Z) := by
  obtain ⟨valid,load,score⟩ := h.reference
  obtain ⟨ok,pay⟩ := D.complete_read G hm valid load
  have eq : (D.complete G).score (D.reference G M Z) = value w M := pay.trans score
  refine ⟨ok,eq,fun Y hy => ?_⟩
  obtain ⟨V,hv,cap,price⟩ := D.complete_write G hy
  rw [eq,price,← f.1]
  have upper := h.upper () hv (fun i => (add_zero _).le.trans (cap i))
  exact (add_zero _).symm.le.trans upper

theorem PricedForest.compiled (f : G.PricedForest M w T) (hm : G.Feasible M)
    (h : Assembly (atGraph G w T) B r rep M () D Z L) :
    let P := D.complete G
    let x := P.encode (D.reference G M Z)
    (∀ v, Exchange (P.domain v) (P.table v)) ∧ Dual.Feasible P.wires P.domain x ∧
      Dual.eval x P.table = value w M ∧
      (∀ y, Dual.Feasible P.wires P.domain y → Dual.eval y P.table ≤ value w M) ∧
      ∀ N, G.Feasible N → ∃ U : D.State, D.Valid U ∧ (∀ i, D.load U i = G.degree N i) ∧
        Dual.Feasible P.wires P.domain (P.encode (D.reference G N U)) ∧
        value w N ≤ Dual.eval (P.encode (D.reference G N U)) P.table := by
  obtain ⟨ok,eq,best⟩ := f.closed hm h
  obtain ⟨ex,feas,opt,score⟩ := (D.complete G).compile_optimal ok best
  refine ⟨ex,feas,score.trans eq,fun y hy => (opt y hy).trans (score.trans eq).le,fun N hn => ?_⟩
  obtain ⟨U,hu,load,pay⟩ := h.lift (W := N) hn.1
    (fun K _ => ((G.feasible_iff_avoids N).mp hn).2 K (Finset.mem_univ _))
  obtain ⟨good,same⟩ := D.complete_read G hn hu load
  exact ⟨U,hu,load,(D.complete G).encode_feasible good,
    pay.trans (((D.complete G).eval_encode _).trans same).ge⟩

end TriangleFree.Graph

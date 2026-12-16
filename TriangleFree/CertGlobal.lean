-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertOrderOpening
public import TriangleFree.CertOrderedMid
public import TriangleFree.CertOrderedExact
public import TriangleFree.LiveGlobal

@[expose] public section

/-!
From reordering at equal positive heights to rational exactness.
Segment counts use the number of rows of the certified history at
the start of each phase. A restarted history can have a different
order from the actual sequence of search insertions.
-/
namespace TriangleFree.Search
open TriangleFree.Dual HeightOrder

variable {n m i j l k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P V : Position W D K} {R : Family n m} {Z : Assignment n m}
    {a : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)} {F : Table n m ℚ}

namespace Position

theorem Iterations.order_bound (hist : Iterations P.ReadyOrder P X j l i k) :
    k ≤ (n*m/2)*(n*m+1)*(n*m+1)*width n m := by
  obtain ⟨phases,runs,count,steps⟩ := hist.bound (fun _ h => h.2.2.2.bound)
  apply steps.trans
  apply Nat.mul_le_mul_right
  have max : j ≤ n*m/2 := by omega
  have le := runs.trans (Nat.mul_le_mul_right (n*m+1) max)
  have both := Nat.mul_le_mul_right (n*m+1) le
  rw [Nat.mul_succ l] at both
  exact (Nat.add_le_add_right count l).trans both

variable (ties : ∀ (X : Position W D K) (f : Fin n → GateTrack m) (R : List (Row n m)),
    X.PriceEndpoint f → PositiveBlocks X.rowHeight (P.ByOrder X f) R)

include ties

theorem ReadyOrder.follow (h : P.ReadyOrder X R) (path : X.PaidPath Y) :
    P.ReadyOrder Y Y.H :=
  ⟨path.funded_from h.1,Finset.Subset.refl _,fun _ ha _ _ _ => ha,
    h.2.2.2.follow ties h.1 path⟩

theorem ReadyOrder.release (valid : P.ReadyOrder X R) (pool : X.Reserve a bad R)
    (run : X.LiveRun a bad V i k) (stop : X.Stopped X a bad V) :
    ∃ U, X.Opening a bad R V U ∧ P.ReadyOrder U (R ∩ U.H) := by
  obtain ⟨Z,d,t,seg,b,hz,rfl,agree,same,pos,funds,hist,keep⟩ :=
    stop.ordered_mid ties pool valid.1 valid.2.2.2
  obtain ⟨f,B,C,track,order,sorted,up,down⟩ := hist.split ties funds seg
  exact order.opening valid pool run stop seg rfl agree same pos funds track sorted up down keep

theorem ordered_rules : LocalRules P.ReadyOrder :=
  ⟨fun valid path _ => valid.follow ties path,
    fun valid _ _ pool run stop => valid.release ties pool run stop⟩

theorem ordered_search (feas : Feasible W D Z) (blank : P.Blank) (mid : P.Between) :
    ∃ X j l i k A, Iterations P.ReadyOrder P X j l i k ∧
      k ≤ (n*m/2)*(n*m+1)*(n*m+1)*width n m ∧ X.Aligned ∧
      X.B.project A = X.A ∧ Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A := by
  obtain ⟨X,j,l,i,k,past,agree⟩ := (ordered_rules ties).solve feas (.initial blank.bare) mid
  obtain ⟨valid,between,_⟩ := past.state
  obtain ⟨A,cert⟩ := valid.2.2.2.certificate between.1 agree
  exact ⟨X,j,l,i,k,A,past,past.order_bound,agree,cert⟩

end Position

theorem exact_of_ties (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z)
    (ties : ∀ d, IndependentOn Finset.univ d → ∀ P : Position W D (perturb F d),
      P.Blank → P.Between → ∀ (X : Position W D (perturb F d)) (f : Fin n → Position.GateTrack m)
        (R : List (Row n m)), X.PriceEndpoint f → PositiveBlocks X.rowHeight (P.ByOrder X f) R) :
    ∃ R A, Dual.Exact W D F R A := by
  apply exact_of_local_restoration exchange feas
  intro d ind P blank mid
  refine ⟨P.ReadyOrder,Position.ordered_rules (ties d ind P blank mid),.initial blank.bare,?_⟩
  intro V j l i k hist aligned
  obtain ⟨valid,between,_⟩ := hist.state
  exact valid.2.2.2.exact between.1 aligned

end TriangleFree.Search

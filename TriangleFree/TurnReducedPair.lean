-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnReduced

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring BookPath Panel Panel.Routing
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {x y z : Transcript n A.edges}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (terminal B).State} (F : Assembly.Copy A B rep D Z L Y)
    (R : A.graph.TurnRule M)
variable (b : Books D A.edges)
variable (h : F.Reduced R b)
include h

theorem reduced_pair :
    TurnRule.OpenPair D (F.readAt b) (F.atGate R b) (F.atStar R b) L M := by
  constructor
  · intro q miss z ok x y left right
    have out := F.internal_out q miss
    have mate := F.mate_out q miss
    obtain ⟨rx,sx,_⟩ := F.at_book R b q out x
    obtain ⟨ry,sy,_⟩ := F.at_book R b (D.mate q) mate y
    rw [rx] at left
    rw [ry] at right
    rw [sx,sy]
    exact h.internal q out miss z ok x y left right
  intro q v hit z ok x y left right
  by_cases inside : q.1 ∈ Set.range F.gate
  · obtain ⟨u,hu,works⟩ := F.installed_pair R b q inside
    have hv := Option.some.inj (hit.symm.trans hu)
    subst u
    exact works z ok x y left right
  obtain ⟨rx,sx,_⟩ := F.at_book R b q inside x
  rw [rx] at left
  rw [sx,(F.at_book R b q inside y).2.2]
  exact h.external q inside v hit z ok x y left right

theorem reduced_reverse :
    ∀ z, A.graph.Admissible M z → ∀ i j x y,
    A.graph.Completed M (L.B i) (L.C i) x z → A.graph.Completed M (L.B j) (L.C j) y z →
      F.moveAt b i j x = -F.moveAt b j i y := by
  intro z ok i j x y left right
  by_cases out : i ∈ Set.range F.gate ∨ j ∈ Set.range F.gate
  · rw [moveAt,moveAt,ite_eq_left out,ite_eq_left out.symm]
    exact (neg_zero : -(0 : ℚ) = 0).symm
  rw [moveAt,moveAt,ite_eq_right out,ite_eq_right (mt Or.symm out)]
  exact h.reverse z ok i j (mt Or.inl out) (mt Or.inr out) x y left right

theorem reduced_stars : F.ReducedStars R (F.atStar R b) := by
  constructor
  · intro v x z c ok q hit out
    rw [(F.at_book R b q out x).2.2]
    exact h.stars.unit c ok q hit out
  · intro v x z c ok
    rw [← h.stars.total c ok]
    exact sum_congr rfl fun q hq => (F.at_book R b q (mem_filter.mp hq).2.2 x).2.2
  intro v x z c ok
  rw [← h.stars.changes c ok]
  exact sum_congr rfl fun q hq => by rw [(F.at_book R b q (mem_filter.mp hq).2.2 x).2.2]

variable (p : BookPath A B r rep) (hm : A.graph.Feasible M)
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page))
include p hm ref prot in
theorem reduced_gates (i : D.I) : GateOK (A := A) D L M Z (F.install R b) i := by
  by_cases inside : i ∈ Set.range F.gate
  · obtain ⟨j,rfl⟩ := inside
    exact F.installed_gate R b p hm ref prot j
  exact h.gate i inside

end TriangleFree.Forest.Stage.Assembly.Copy

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchConnected

@[expose] public section

/-! A strong edge with positive rebate fixes both directions away from
its endpoints. No edge along either branch can return to the other hub. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v : Fin n} {d : Fin m}

theorem Mark.child (m : P.Mark b a) (l : P.Laws) (h : P.Adj a u) (bu : b ≠ u) :
    P.Parent u a := by
  have no : ¬P.Mark u a := fun g => bu (l.unique m g)
  exact ⟨(l.marked h).resolve_right no,no⟩

theorem Laws.outward (l : P.Laws) (ba : G.Links d b a) (strong : P.Strong d)
    (pos : 0 < P.rebate a b) (h : P.Adj a u) (bu : b ≠ u) : P.Parent u a := by
  have m : P.Mark b a := by
    by_contra no
    have adj : P.Adj a b := ⟨d,ba.symm,P.strong_eligible strong⟩
    have par : P.Parent b a := ⟨(l.marked adj).resolve_right no,no⟩
    exact pos.ne' ((l.prices par ba.symm).2.2.2.2 strong)
  exact m.child l h bu

theorem Parent.next (h : P.Parent u a) (l : P.Laws) (adj : P.Adj u v) (av : a ≠ v) :
    P.Parent v u := h.1.child l adj av

theorem Laws.no_back (l : P.Laws) (ba : P.Adj b a) (au : P.Adj a u) (uv : P.Adj u v)
    (bu : b ≠ u) (av : a ≠ v) (bv : b ≠ v) : ¬P.Adj b u ∧ ¬P.Adj b v := by
  refine ⟨fun h => l.no_triangle ba h au,fun h => ?_⟩
  have na := ba.ne
  have nu := au.ne
  obtain ⟨e,he,ge⟩ := ba
  obtain ⟨f,hf,gf⟩ := au
  have r := Route.step he ge (by simp [na,bu])
    (Route.step hf gf (by simp [nu]) (Route.point (P := P) u))
  have mem := r.middle l bu h uv.symm
  simp [av.symm,bv.symm,uv.ne.symm] at mem

end TriangleFree.Forest.Model

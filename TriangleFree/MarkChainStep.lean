-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkChainLift

@[expose] public section

namespace TriangleFree.Graph
open Finset Signs
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k}
    {ι : Fin k → Fin m} {M : Word m} {D : Finset (Fin k)}
variable {d t : ℕ} {L : Graph n d} {edge : Fin d → Fin k} {page : L.Page → H.Page}

namespace TurnRule

/-- A suffix can use any edge of its initial graph except an edge still
present at the terminal stage. The first map is in original coordinates. -/
def Between (R : G.TurnRule M) (ι : Fin k → Fin m) (π : Fin t → Fin k) : Prop :=
  ∀ K v i j, R.pair K v i j → (∃ e, ι e = i) ∧ ∀ u, ι (π u) ≠ i

end TurnRule

theorem StepRule.prepend (Q : H.StepRule ι M D)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (C : H.Cut D L edge page)
    {R : G.TurnRule M} {π : Fin t → Fin d} (tail : R.Between (ι ∘ edge) π) :
    ∃ S : G.TurnRule M, S.Between ι (edge ∘ π) ∧ Q.Held S ∧ S.Keeps R := by
  let U := Q.liftRule inj same
  have apart : U.Apart R := by
    rintro K v _ _ k ⟨i,j,rfl,rfl,h⟩ h'
    obtain ⟨a,eq⟩ := (tail K v _ _ h').1
    exact C.outside a ((inj eq).symm ▸ Q.uses K v i j h)
  refine ⟨U.join R apart,?_,fun K v e f h => .inl (Q.lift_held inj same K v e f h),
    U.join_right R apart⟩
  rintro K v i j (⟨a,b,rfl,rfl,h⟩|h)
  · refine ⟨⟨a,rfl⟩,fun u eq => ?_⟩
    have sameEdge : edge (π u) = a := inj eq
    exact C.outside (π u) (sameEdge.symm ▸ Q.uses K v a b h)
  obtain ⟨⟨a,eq⟩,out⟩ := tail K v i j h
  exact ⟨⟨edge a,eq⟩,out⟩

end TriangleFree.Graph

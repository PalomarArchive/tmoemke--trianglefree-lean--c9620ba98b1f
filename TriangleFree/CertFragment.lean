-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertProjection

@[expose] public section

/-!
An interval of a cut history. It can start immediately after any
stored row, so its initial layout may already have active groups.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

open Position

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y Z : Cut W D K} {L : Fin n → List (ParitySite m)} {R : List (Row n m)}

inductive Fragment (P : Cut W D K) :
    Cut W D K → (Fin n → List (ParitySite m)) → List (Row n m) → Prop
  | start : Fragment P P (fun _ => []) []
  | move {X : Cut W D K} {L : Fin n → List (ParitySite m)} {R : List (Row n m)}
      {q A c} (prev : Fragment P X L R) (act : Light X.L X.S X.G q A c) :
      Fragment P (X.refresh act) L R
  | push {X Y : Cut W D K} {L : Fin n → List (ParitySite m)} {R : List (Row n m)}
      {i} {T : X.L.Round i} {r} (prev : Fragment P X L R) (pos : X.Positive)
      (step : X.Step T Y r) :
      Fragment P Y (fun v => L v ++ T.sites X.A v) (R ++ [T.newRow X.B X.A X.c])

namespace Fragment

theorem gates (h : P.Fragment X L R) : P.GateStack (fun _ => Finset.univ) X := by
  induction h with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ _ step ih => exact .push ih step (fun _ _ _ => Finset.mem_univ _)

theorem subset (h : P.Fragment X L R) : P.H ⊆ X.H := h.gates.subset

theorem rows (h : P.Fragment X L R) : X.H = P.H ∪ R.toFinset := by
  induction h with
  | start => simp
  | move _ _ ih => exact ih
  | push _ _ step ih => rw [step.row]; ext; simp [ih]

theorem append {K' S} (h : P.Fragment X L R) (t : X.Fragment Y K' S) :
    P.Fragment Y (fun v => L v ++ K' v) (R ++ S) := by
  induction t with
  | start => simpa
  | move _ act ih => exact .move ih act
  | push _ pos step ih => simpa only [List.append_assoc] using Fragment.push ih pos step

end Fragment
end TriangleFree.Search.Cut

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertProjection
public import TriangleFree.CertReplace

@[expose] public section

/-!
Static histories with the actual insertion order of their rows.
The order survives replacement of the final stored representation
by any equivalent one, without requiring agreement of live prices.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y : Cut W D K} {L : Fin n → List (ParitySite m)} {R : List (Row n m)}

inductive Chronicle (P : Cut W D K) :
    Cut W D K → (Fin n → List (ParitySite m)) → List (Row n m) → Prop
  | start (bare : P.Bare) : Chronicle P P (fun _ => []) []
  | move {X : Cut W D K} {L : Fin n → List (ParitySite m)} {R : List (Row n m)}
      {q A c} (prev : Chronicle P X L R) (act : Light X.L X.S X.G q A c) :
      Chronicle P (X.refresh act) L R
  | push {X Y : Cut W D K} {L : Fin n → List (ParitySite m)} {R : List (Row n m)}
      {i} {T : X.L.Round i} {r} (prev : Chronicle P X L R) (pos : X.Positive)
      (step : X.Step T Y r) :
      Chronicle P Y (fun v => L v ++ T.sites X.A v) (R ++ [T.newRow X.B X.A X.c])

namespace Chronicle
variable (h : P.Chronicle X L R)
include h

theorem projection : P.ProjectionHistory X L := by
  induction h with
  | start bare => exact .start bare
  | move _ act ih => exact .move ih act
  | push _ pos step ih => exact .push ih pos step

theorem rows : R.toFinset = X.H := by
  induction h with
  | start bare => simp [bare.empty]
  | move _ _ ih => exact ih
  | push _ _ step ih =>
    rw [step.row,List.toFinset_append,ih]
    ext
    simp [or_comm]

theorem length : R.length = X.H.card := by
  induction h with
  | start bare => simp [bare.empty]
  | move _ _ ih => exact ih
  | push _ _ step ih => simp [ih,step.size]

theorem nodup : R.Nodup := by
  induction h with
  | start => simp
  | move _ _ ih => exact ih
  | push prev _ step ih =>
    rw [List.nodup_append_comm,List.singleton_append,List.nodup_cons]
    exact ⟨fun mem => step.new (Finset.subset_of_eq prev.rows (List.mem_toFinset.mpr mem)),ih⟩

theorem replace (e : X.Equivalent Y) (ne : R ≠ []) : P.Chronicle Y L R := by
  induction h with
  | start => contradiction
  | move _ act ih => exact ih ((Equivalent.refl _).refresh_right act |>.trans e) ne
  | push prev pos step =>
    obtain ⟨act,last⟩ := step.retarget e
    exact .move (.push prev pos last) Y.now

theorem congr (e : X.Equivalent Y) : ∃ Q, P.Equivalent Q ∧ Q.Chronicle Y L R := by
  induction h with
  | start bare => exact ⟨Y,e,.start (e.bare bare)⟩
  | move _ act ih => exact ih ((Equivalent.refl _).refresh_right act |>.trans e)
  | push prev pos step =>
    obtain ⟨act,last⟩ := step.retarget e
    exact ⟨P,.refl _,.move (.push prev pos last) Y.now⟩

end Chronicle
end TriangleFree.Search.Cut

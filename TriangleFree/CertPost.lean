-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertFragment

@[expose] public section

/-!
A fragment compares two maxima over the same original score. With the
frozen adjustments included in that score, arbitrary residual prices
can be used at its two ends. No intermediate active word or live price
trajectory is required.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {B : Fin n → List (ParitySite m)} {R : List (Row n m)}

theorem shifted_fiber (X : Cut W D K) (p : Port n m → ℝ) (v : Fin n) :
    FiberMax (D v) (fun U => priced K X.H X.B.π X.B.fee v U + priceScore p v (X.B.f v U))
      (X.B.f v) (shift X.G p v) := by
  refine ⟨fun U hu => add_le_add_left ((X.B.fiber v).bound U hu) _,fun U hu => ?_⟩
  obtain ⟨A,ha,rfl,eq⟩ := (X.B.fiber v).attained U hu
  exact ⟨A,ha,rfl,by rw [eq]; rfl⟩

private theorem post_fiber {S : Finset (Word m)} {F G H : Word m → ℝ}
    {f g : Word m → Word m} (pre : FiberMax S F f G) (post : FiberMax S F (g ∘ f) H) :
    FiberMax (S.image f) G g H := by
  have bound (U) (hu : U ∈ S.image f) : G U ≤ H (g U) := by
    obtain ⟨A,ha,rfl,eq⟩ := pre.attained U hu
    exact eq.symm.trans_le (post.bound _ ha)
  refine ⟨bound,fun U hu => ?_⟩
  rw [Finset.image_image] at hu
  obtain ⟨A,ha,rfl,eq⟩ := post.attained U hu
  have mem := Finset.mem_image_of_mem f ha
  exact ⟨f A,mem,rfl,le_antisymm (bound _ mem) (eq.symm.trans_le (pre.bound _ ha))⟩

namespace Fragment
variable (h : X.Fragment Y B R)
include h

theorem map (v) : Y.B.f v = ParitySites.project (B v) ∘ X.B.f v := by
  induction h with
  | start => rfl
  | move _ _ ih => exact ih
  | @push A C F G i T r prev pos step ih =>
    rw [step.sites,(Position.GateTrack.append_blocks (F v) (T.sites A.A v)
      (X.B.f v) (Position.GateTrack.empty m)).1,← ih]
    rfl

theorem domain (v) : Y.S v = (X.S v).image (ParitySites.project (B v)) := by
  rw [Y.B.dom,X.B.dom,h.map,Finset.image_image]

theorem post {p q : Port n m → ℝ} (raw : ∀ v U,
    priced K Y.H Y.B.π Y.B.fee v U + priceScore q v (Y.B.f v U) =
      priced K X.H X.B.π X.B.fee v U + priceScore p v (X.B.f v U)) :
    (∀ v, Y.S v = (X.S v).image (ParitySites.project (B v))) ∧
    (∀ v, FiberMax (X.S v) (shift X.G p v) (ParitySites.project (B v)) (shift Y.G q v)) := by
  refine ⟨h.domain,fun v => ?_⟩
  have right := Y.shifted_fiber q v
  have eq : (fun U => priced K Y.H Y.B.π Y.B.fee v U + priceScore q v (Y.B.f v U)) =
      (fun U => priced K X.H X.B.π X.B.fee v U + priceScore p v (X.B.f v U)) := funext (raw v)
  rw [eq,h.map] at right
  rw [X.B.dom]
  exact post_fiber (X.shifted_fiber p v) right

end Fragment
end TriangleFree.Search.Cut

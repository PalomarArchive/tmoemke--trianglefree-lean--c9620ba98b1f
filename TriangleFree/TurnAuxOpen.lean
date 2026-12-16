-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAuxPair

@[expose] public section

namespace TriangleFree.Graph
open Wiring Wiring.Panel Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {x y z : Transcript n m}
    {U V : Finset (Fin n)}
variable {G} (D : Panel n)
open Wiring.Panel.Routing

namespace TurnRule
variable (R : G.TurnRule M)
    (source : D.Pin → D.I) (send : D.I → D.I → Transcript n m → ℚ)
    (firstSignal firstIncidence : Transcript n m → D.Pin → ℚ)
    {w : Vec m} (L : D.Layout G w) (Z : D.State)

structure OpenStars : Prop where
  unit : ∀ {v : Fin n} {x z}, G.Completed M ∅ {v} x z → G.Admissible M z →
    ∀ p : D.Pin, D.outlet p = some v → firstIncidence x p ≠ 0 → |firstIncidence x p| = 1
  balanced : ∀ {v : Fin n} {x z}, G.Completed M ∅ {v} x z → G.Admissible M z →
    (∑ p ∈ univ.filter (fun p : D.Pin => D.outlet p = some v), firstIncidence x p) =
      ∑ i : Fin m, (R.signs x v false (Fin.castAdd 2 i) : ℚ)
  changes : ∀ {v : Fin n} {x z}, G.Completed M ∅ {v} x z → G.Admissible M z →
    (∑ p ∈ univ.filter (fun p : D.Pin => D.outlet p = some v),
      (if D.pinBit Z p then -1 else 1) * |firstIncidence x p|) =
      G.degree (reported x) v - G.degree M v

end TurnRule
end TriangleFree.Graph

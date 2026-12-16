-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertFragment

@[expose] public section

/-!
When a linear exterior price is pulled back across a round,
the output prices at real visits become parity bonuses. Retain
only the exterior linear terms and add the frozen differences.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}

noncomputable def before (X : Cut W D K) (T : X.L.Round k) (Y : Cut W D K)
    (q : Port n m → ℝ) : Port n m → ℝ :=
  (X.p - Y.p) + (fun a => if T.away a then q a else 0)

inductive Pull (P : Cut W D K) :
    Cut W D K → (Fin n → List (ParitySite m)) → List (Row n m) →
      (Port n m → ℝ) → (Port n m → ℝ) → Prop
  | start {p} : Pull P P (fun _ => []) [] p p
  | move {X : Cut W D K} {L R p q} {u A c}
      (prev : Pull P X L R p q) (act : Light X.L X.S X.G u A c) :
      Pull P (X.refresh act) L R p q
  | push {X Y : Cut W D K} {L R p q} {i} {T : X.L.Round i} {r}
      (prev : Pull P X L R p (X.before T Y q)) (pos : X.Positive)
      (step : X.Step T Y r) :
      Pull P Y (fun v => L v ++ T.sites X.A v) (R ++ [T.newRow X.B X.A X.c]) p q

end TriangleFree.Search.Cut

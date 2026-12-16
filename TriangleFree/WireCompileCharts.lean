-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompileLocal

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Charts
variable (D : P.Charts G M w)
variable [Nonempty P.I] {X : P.State} (hx : P.Valid X)
    (best : ∀ Y, P.Valid Y → P.score Y ≤ P.score X)

include hx best in
theorem compile (ok : D.Consistent) (localData : ∀ i, D.Local X i) :
    ∃ J : G.ChartPlan M w P.gates P.arity, J.Consistent ∧ ∀ i, J.Local i := by
  refine ⟨D.uniform hx best,D.uniform_consistent hx best ok,?_⟩
  intro v
  obtain ⟨i,rfl⟩ := P.index.surjective v
  exact D.uniform_local hx best i (localData i)

end Charts
end TriangleFree.Wiring.Panel

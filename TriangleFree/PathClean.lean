-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTraceInsert

@[expose] public section

/-!
The exterior of a path is disjoint from all its tests, and excludes
its top coordinate. This lets a later insertion project the exterior
without changing any output already on the path.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m h : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {p : Port n m} {out : Word m → Fin (h+1) → ZMod 2}
    {ori : Word m → Bool} {l : Fin (h+1)}

def PathView.Clean (V : X.PathView p out ori l) : Prop :=
  (∀ z, Disjoint V.exterior (V.tests z)) ∧ p.2 ∉ V.exterior

structure CleanPath (X : Position W D K) (p : Port n m)
    (out : Word m → Fin (h+1) → ZMod 2) (ori : Word m → Bool) : Prop where
  mark : X.L.marked p
  top : ∀ Z ∈ D p.1, out Z (Fin.last h) = X.output p Z
  views : ∀ l, ∃ V : X.PathView p out ori l, V.Clean

theorem CleanPath.model (path : X.CleanPath p out ori) : X.PathModel p out ori :=
  ⟨path.mark,path.top,fun l => ⟨(path.views l).choose⟩⟩

theorem CleanPath.refresh (path : X.CleanPath p out ori)
    {q A c} (act : Active X.L X.S X.G q A c) :
    (X.refresh act).CleanPath p out ori := by
  refine ⟨path.mark,path.top,fun l => ?_⟩
  obtain ⟨V,hV⟩ := path.views l
  exact ⟨⟨V.view,V.base,V.tests,V.ref,V.fees,V.left,V.right,V.exterior,V.ne,V.pair,
    V.nested,V.off,V.linear,V.read,V.child,V.nonneg,V.lower,V.frozen,V.exchange,V.fiber⟩,hV⟩

end TriangleFree.Search.Position

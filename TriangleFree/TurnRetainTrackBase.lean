-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainPay
public import TriangleFree.TurnTrack

@[expose] public section

namespace TriangleFree.Wiring
open Finset TriangleGate
variable {n m r : ℕ} {G : Graph n m} {K : G.Page}

/-- Two consecutive positions per vertex of the triangle gate. -/
def pagePair : Fin 6 ≃ Fin 3 × Fin 2 where
  toFun j := (vertex j,⟨j.val % 2,by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val,by omega⟩
  left_inv := by decide
  right_inv := by decide

def pageSplit (A : Word 6) (v : Fin 3) (b : Fin 2) := A (pagePair.symm (v,b))

theorem pagePair_vertex (j : Fin 6) : (pagePair j).1 = vertex j := rfl

theorem pageSplit_sum (q : TriOrder K) (A : Word 6) (v : Fin 3) :
    (∑ j, if q.u (vertex j) = q.u v then bit (A j) else 0) =
      ∑ b, bit (pageSplit A v b) := by
  rw [← Equiv.sum_comp pagePair.symm,Fintype.sum_prod_type]
  simp [← pagePair_vertex,q.vertex_injective.eq_iff,pageSplit]

namespace Track

structure PageData (D : Track 3 m r) (K : G.Page) (M N : Word m) : Prop where
  edges : D.edges = K.val
  changes : D.C = K.val.filter (fun i => M i ≠ N i)
  left : ∀ v i, i ∈ K.val → D.X v (D.index i) =
    if (G.edge i).1 = (triOrder K).u v ∨ (G.edge i).2 = (triOrder K).u v then M i else false
  right : ∀ v i, i ∈ K.val → D.Y v (D.index i) =
    if (G.edge i).1 = (triOrder K).u v ∨ (G.edge i).2 = (triOrder K).u v then N i else false

end Track
end TriangleFree.Wiring

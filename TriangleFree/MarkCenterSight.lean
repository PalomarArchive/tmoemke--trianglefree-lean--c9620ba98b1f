-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCenter
public import TriangleFree.MarkPage

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f c : Fin m} {K L : G.Page} {M N : Word m}

namespace MarkCenter
variable (h : P.MarkCenter T M N K w e f)
include h

theorem no_leaf (hk : P.Sight T M N K) (hl : P.Leaf T M N f L) : False := by
  obtain ⟨hl,vis,x,out,i,j,p,q,J⟩ := hl
  obtain rfl := h.other L hl J.mem vis
  exact disjoint_left.mp (P.chords_disjoint_fan T (tint M N) f i) hk.1
    (J.fan_iff.mpr ⟨hl,out,vis _ J.turn.mem⟩)

theorem other_sight (hl : P.Sight T M N L) (hit : f ∈ L.val) : L = K :=
  h.other L (mem_chords.mp hl.1).1 hit hl.2

theorem base_sight (hl : P.Sight T M N L) (hit : e ∈ L.val) : L = K :=
  h.centered L hl.1 hit hl.2

end MarkCenter
end TriangleFree.Forest.Model

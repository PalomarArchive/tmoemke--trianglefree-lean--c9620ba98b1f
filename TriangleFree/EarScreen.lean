-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarTwo
public import TriangleFree.EarClosed

@[expose] public section

/-! The two-odd-vertex test applies to fully queried components only.
Parity can change on an incomplete component. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {B : DoubleWord n m}

def Paired (M : Word m) (s : Finset (Fin n × Star m)) : Prop :=
  let U := G.unionAdj M (reported s)
  ∀ A, Tri U A → (∀ v ∈ component U A, innerQuery s v) →
    (oddVerts (G.paint M) (G.paint (reported s)) (Link U A) (component U A)).card ≤ 2

theorem paired_encode (hm : G.Feasible M) (hb : G.DoubleFeasible B)
    (rigid : G.Rigid M (first B)) (tags : Fin n → Fin 8 → Fin 3)
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s) :
    G.Paired M s := by
  intro A t closed
  obtain ⟨tri,vertices,links,painted⟩ := G.closed_agree hb tags r t closed
  have two := G.visible_two hm hb.left rigid tri
  rw [vertices,links] at two
  refine le_trans (le_of_eq (congrArg Finset.card ?_)) two
  apply filter_congr
  intro x hx
  simp only [multi,count,painted x hx]

end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnOrient
public import TriangleFree.TurnStarChoice

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}
namespace TurnRule
variable (R : G.TurnRule M)

/-- Change only the component contributions to the first-copy star.
The sum uses distinct views, irrespective of how many seed triangles
at this vertex lead to the same component. -/
noncomputable def ordinary (x : Transcript n m) (v : Fin n) (i : Fin m) : ℤ :=
  G.raw M x v i + ∑ K ∈ G.views M x v,
    if i ∈ K.1 then R.direction K i v - G.raw M x v i else 0

noncomputable def signs (x : Transcript n m) (v : Fin n) : Bool → Fin (m+2) → ℤ
  | false => Fin.append (R.ordinary x v)
      (fun j => G.readSign (G.double M) v (answer x v) false (Fin.natAdd m j))
  | true => G.readSign (G.double M) v (answer x v) true

theorem signs_first (x : Transcript n m) (v : Fin n) (i : Fin m) :
    R.signs x v false (Fin.castAdd 2 i) = R.ordinary x v i := Fin.append_left ..

theorem signs_slack (x : Transcript n m) (v : Fin n) (j : Fin 2) :
    R.signs x v false (Fin.natAdd m j) =
      G.readSign (G.double M) v (answer x v) false (Fin.natAdd m j) := Fin.append_right ..

theorem on_view (hK : K ∈ G.views M x v) (hi : i ∈ K.1) :
    R.ordinary x v i = R.direction K i v := by
  rw [ordinary,sum_eq_single_of_mem K hK,ite_eq_left hi,add_sub_cancel]
  intro L hL ne
  exact ite_eq_right (fun hj => ne (G.views_unique hL hK hj hi))

theorem singleton (miss : ¬∃ K ∈ G.views M x v, i ∈ K.1) :
    R.ordinary x v i = G.raw M x v i := by
  rw [ordinary,sum_eq_zero,add_zero]
  exact fun K hK => ite_eq_right (fun hi => miss ⟨K,hK,hi⟩)

theorem endpoints (ok : G.Admissible M x)
    (left : innerQuery x (G.edge i).1) (right : innerQuery x (G.edge i).2) :
    R.ordinary x (G.edge i).1 i = -R.ordinary x (G.edge i).2 i := by
  by_cases seen : ∃ K ∈ G.views M x (G.edge i).1, i ∈ K.1
  · obtain ⟨K,hK,hi⟩ := seen
    rw [R.on_view hK hi,R.on_view (G.views_other hK hi) hi,R.opposite]
  have no : ¬∃ K ∈ G.views M x (G.edge i).2, i ∈ K.1 := by
    rintro ⟨K,hK,hi⟩
    exact seen ⟨K,G.views_other_rev hK hi,hi⟩
  rw [R.singleton seen,R.singleton no]
  exact ok.screens.signed.ordinary _ _ _ _ (answer_mem left) (answer_mem right)

variable (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V)

include c ok hv in
theorem answer_same : answer x v = answer z v :=
  ok.coherent _ _ _ (c.inside (answer_mem (c.queried hv)))
    (answer_mem ⟨_,c.inside (answer_mem (c.queried hv))⟩)

include c ok hv in
theorem signs_same : R.signs x v = R.signs z v := by
  funext b
  have eq : R.ordinary x v = R.ordinary z v := by
    funext j
    simp only [ordinary,raw,c.views_eq ok hv,answer_same c ok hv]
  cases b <;> simp only [signs,eq,answer_same c ok hv]

include c ok hv in
theorem sum_same : ∑ i, R.ordinary x v i = ∑ i, G.raw M x v i := by
  unfold ordinary
  rw [sum_add_distrib,sum_comm (s := univ) (t := G.views M x v)]
  apply add_eq_left.mpr
  refine sum_eq_zero fun K hK => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
    R.component_total (c.orientable ok hv hK),G.demand_at (c.coherence ok) hK (c.queried hv),sub_self]

include c ok hv in
theorem balanced (b : Bool) : ∑ j, R.signs x v b j = 0 := by
  have bal := c.screens.signed.balance _ _ (answer_mem (c.queried hv)) b
  cases b with
  | true => exact bal
  | false =>
    rw [Fin.sum_univ_add] at bal ⊢
    simp only [R.signs_first,R.signs_slack,R.sum_same c ok hv]
    exact bal

end TurnRule
end TriangleFree.Graph

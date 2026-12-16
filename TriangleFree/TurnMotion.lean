-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAtStar

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}
namespace TurnRule
variable (R : G.TurnRule M)
open Wiring

noncomputable def turns (x : Transcript n m) (v : Fin n) (b : Bool) :=
  starChoice (G.slots (G.double M) b v) (starSlots (answer x v) b)
    (R.signs x v b) (R.request x v b)

/-- A legal answer fixes both signed stars and both complete turn
maps. On a shared center all choices are independent of the chart. -/
theorem motion (hm : G.Feasible M) (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) (b : Bool) :
    ExtendsTurns (G.slots (G.double M) b v) (starSlots (answer x v) b)
      (R.signs x v b) (R.request x v b) (R.turns x v b) :=
  G.star_turn hm c.legal (answer_mem (c.queried hv)) b _ _
    (fun p => (R.size c ok hv b p).1) (fun p => (R.size c ok hv b p).2)
    (R.balanced c ok hv b) (R.disjoint ..) (R.compatible c ok hv b)

theorem turns_same (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) : R.turns x v = R.turns z v := by
  have req : R.request x v = R.request z v := by
    funext b i j
    rw [request,request,c.views_eq ok hv]
  funext b
  rw [turns,turns,R.signs_same c ok hv,answer_same c ok hv,req]

theorem keeps (hm : G.Feasible M) (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) (hK : K ∈ G.views M x v) (pair : R.pair K v i j) :
    R.turns x v false (Fin.castAdd 2 i) = Fin.castAdd 2 j :=
  (R.motion hm c ok hv false).2.1 _ _ ⟨rfl,K,hK,i,j,rfl,rfl,pair⟩

theorem signs_edge (ok : G.Admissible M z) {U' V' : Finset (Fin n)}
    (left : G.Completed M U V x z) (right : G.Completed M U' V' y z)
    (hl : (G.edge i).1 ∈ G.centers M (reported x) U V)
    (hr : (G.edge i).2 ∈ G.centers M (reported y) U' V') (b : Bool) :
    R.signs x (G.edge i).1 b (Fin.castAdd 2 i) =
      -R.signs y (G.edge i).2 b (Fin.castAdd 2 i) := by
  rw [R.signs_same left ok hl,R.signs_same right ok hr]
  have l : innerQuery z (G.edge i).1 := ⟨_,left.inside (answer_mem (left.queried hl))⟩
  have r : innerQuery z (G.edge i).2 := ⟨_,right.inside (answer_mem (right.queried hr))⟩
  cases b with
  | false =>
    rw [R.signs_first,R.signs_first]
    exact R.endpoints ok l r
  | true => exact ok.screens.signed.ordinary _ _ _ _ (answer_mem l) (answer_mem r)

theorem signs_vertical (ok : G.Admissible M z) {U' V' : Finset (Fin n)}
    (left : G.Completed M U V x z) (right : G.Completed M U' V' y z)
    (hl : v ∈ G.centers M (reported x) U V)
    (hr : v ∈ G.centers M (reported y) U' V') (j : Fin 2) :
    R.signs x v false (Fin.natAdd m j) = -R.signs y v true (Fin.natAdd m j) := by
  rw [R.signs_same left ok hl,R.signs_same right ok hr,R.signs_slack]
  have h : innerQuery z v := ⟨_,left.inside (answer_mem (left.queried hl))⟩
  exact ok.screens.signed.slack _ _ (answer_mem h) _

theorem edge_size (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V)
    (hit : (G.edge i).1 = v ∨ (G.edge i).2 = v) :
    |(R.signs x v false (Fin.castAdd 2 i) : ℚ)| = |diff M (reported x) i| := by
  have size := R.size c ok hv false (Fin.castAdd 2 i)
  dsimp only at size
  rw [G.star_old,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
    ite_eq_left hit,ite_eq_left hit] at size
  by_cases eq : M i = reported x i
  · rw [size.2 eq,diff,eq]
    simp
  rcases size.1 eq with h|h <;> rw [h,diff] <;> cases a : M i <;> cases b : reported x i <;>
    simp [bit,a,b] at eq ⊢

end TurnRule
end TriangleFree.Graph

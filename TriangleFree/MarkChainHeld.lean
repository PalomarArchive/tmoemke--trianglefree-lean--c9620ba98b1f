-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkChain
public import TriangleFree.TurnMotion

@[expose] public section

namespace TriangleFree.Graph.StepRule.Held
open Finset
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k}
    {ι : Fin k → Fin m} {M : Word m} {D : Finset (Fin k)}
    {R : G.TurnRule M} {Q : H.StepRule ι M D}
    {x y z : Transcript n m} {U V U' V' : Finset (Fin n)}
    {u v : Fin n} {W : TurnKey n m} {i j : Fin k}
    (h : Q.Held R)

include h

/-- A reader at any center of the component can specify a turn
which the physical reader at the turning vertex recovers exactly. -/
theorem transfer (c : G.Completed M U V x z) (d : G.Completed M U' V' y z)
    (ok : G.Admissible M z) (hu : u ∈ G.centers M (reported x) U V)
    (hv : v ∈ G.centers M (reported y) U' V')
    (key : W ∈ G.views M x u) (pair : Q.pair W v i j) :
    W ∈ G.views M y v := by
  rw [c.views_eq ok hu] at key
  rw [d.views_eq ok hv]
  obtain ⟨hit,ends,_⟩ := R.valid _ _ _ _ (h _ _ _ _ pair)
  obtain ⟨l,r⟩ := G.views_both key hit
  rcases ends with rfl|rfl
  · exact l
  exact r

theorem motion (hm : G.Feasible M) (c : G.Completed M U V x z)
    (ok : G.Admissible M z) (hv : v ∈ G.centers M (reported x) U V)
    (key : W ∈ G.views M x v) (pair : Q.pair W v i j) :
    let a := Fin.castAdd 2 (ι i)
    let b := Fin.castAdd 2 (ι j)
    R.turns x v false a = b ∧ R.turns x v false b = a ∧
    R.signs x v false b = -R.signs x v false a ∧
    (R.signs x v false a = 1 ∨ R.signs x v false a = -1) := by
  have forced := h _ _ _ _ pair
  have act := R.compatible c ok hv false (Fin.castAdd 2 (ι i)) (Fin.castAdd 2 (ι j))
    ⟨rfl,W,key,_,_,rfl,rfl,forced⟩
  exact ⟨R.keeps hm c ok hv key forced,
    R.keeps hm c ok hv key ((R.pairs W v).swap forced),
    act.2.2.2,(R.size c ok hv false _).1 act.1⟩

/-- The two sources need only complete restrictions of a common
record. The second need not have chosen the first reader's seed. -/
theorem joint (hm : G.Feasible M) (c : G.Completed M U V x z)
    (d : G.Completed M U' V' y z) (ok : G.Admissible M z)
    (hx : v ∈ G.centers M (reported x) U V) (hy : v ∈ G.centers M (reported y) U' V')
    (key : W ∈ G.views M x v) (pair : Q.pair W v i j) :
    let a := Fin.castAdd 2 (ι i)
    let b := Fin.castAdd 2 (ι j)
    R.turns x v false a = b ∧ R.turns y v false b = a ∧
    R.signs y v false b = -R.signs x v false a ∧
    R.signs y v false a = -R.signs x v false b := by
  have eq := (R.signs_same c ok hx).trans (R.signs_same d ok hy).symm
  have other := h.transfer c d ok hx hy key pair
  obtain ⟨f,_,neg,_⟩ := h.motion hm c ok hx key pair
  refine ⟨f,(h.motion hm d ok hy other pair).2.1,?_,?_⟩
  · rw [← eq,neg]
  rw [← eq,neg,neg_neg]

end TriangleFree.Graph.StepRule.Held

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBlock

@[expose] public section

/-! Sum the terminal cells over the disjoint partition of the surviving
edge set. The physical reader needs only its own completed center. -/
namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring TurnPath Query LocalTurn
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {v : Fin n} {x z : Transcript n A.edges} {U V : Finset (Fin n)}
    (p : BookPath A B r rep) (R : A.graph.TurnRule M)
    {Y : (terminal B).State}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (hm : A.graph.Feasible M) (c : A.graph.Completed M U V x z) (ok : A.graph.Admissible M z)
    (hv : v ∈ A.graph.centers M (reported x) U V)

include p ref hm c ok hv

theorem terminal_unit (i : Separation.Index B.model.T) (j : Fin ((terminal B).cell i).width)
    (hit : (separatedTile B.graph B.model.T B.model.w i).loc j = v)
    (ne : incidence rep R Y x i j ≠ 0) : |incidence rep R Y x i j| = 1 :=
  (p.terminal_block R ref hm c ok hv i).unit j
    ((@mem_filter _ (fun j => (separatedTile B.graph B.model.T B.model.w i).loc j = v)
      (fun _ => decEq _ _) _ _).mpr ⟨mem_univ _,hit⟩) ne

theorem terminal_total :
    (∑ i : Separation.Index B.model.T, ∑ j : Fin ((terminal B).cell i).width,
      if (separatedTile B.graph B.model.T B.model.w i).loc j = v then incidence rep R Y x i j else 0) =
      ∑ e : Fin B.edges, (R.signs x v false (Fin.castAdd 2 (rep.edge e)) : ℚ) := by
  refine Eq.trans ?_ ((Separation.partition B.model.T p.chain.2).sum
    (fun e => (R.signs x v false (Fin.castAdd 2 (rep.edge e)) : ℚ)))
  refine sum_congr rfl fun i _ => ?_
  have h := (p.terminal_block R ref hm c ok hv i).total
  have inj : Function.Injective (fun e => Fin.castAdd 2 (rep.edge e)) :=
    fun _ _ e => p.coordinates.1 (Fin.castAdd_injective _ _ e)
  rw [sum_image inj.injOn] at h
  exact (@sum_filter _ _ _ _ (fun j => (separatedTile B.graph B.model.T B.model.w i).loc j = v)
    (fun _ => decEq _ _) (incidence rep R Y x i)).symm.trans h

theorem terminal_changes :
    (∑ i : Separation.Index B.model.T, ∑ j : Fin ((terminal B).cell i).width,
      if (separatedTile B.graph B.model.T B.model.w i).loc j = v then
        sign (Y i) j * |incidence rep R Y x i j| else 0) =
      ∑ e : Fin B.edges, diff (A.graph.slots (A.graph.double M) false v)
        (starSlots (answer x v) false) (Fin.castAdd 2 (rep.edge e)) := by
  refine Eq.trans ?_ ((Separation.partition B.model.T p.chain.2).sum
    (fun e => diff (A.graph.slots (A.graph.double M) false v)
      (starSlots (answer x v) false) (Fin.castAdd 2 (rep.edge e))))
  refine sum_congr rfl fun i _ => ?_
  have h := (p.terminal_block R ref hm c ok hv i).changes
  have inj : Function.Injective (fun e => Fin.castAdd 2 (rep.edge e)) :=
    fun _ _ e => p.coordinates.1 (Fin.castAdd_injective _ _ e)
  rw [sum_image inj.injOn] at h
  exact (@sum_filter _ _ _ _ (fun j => (separatedTile B.graph B.model.T B.model.w i).loc j = v)
    (fun _ => decEq _ _) (fun j => sign (Y i) j * |incidence rep R Y x i j|)).symm.trans h

end TriangleFree.Forest.Stage.BookPath

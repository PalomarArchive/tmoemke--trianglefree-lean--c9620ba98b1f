-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBlockBase
public import TriangleFree.TurnTerminal

@[expose] public section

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

private theorem physical_eq {r q : ℕ} {X Y : Word r} {z : Fin r → ℤ}
    {W : Word q} {u : Vec q} {s t : Finset (Fin q)} {g k : Finset (Fin r)}
    (log : g = k) (phys : s = t) (part : Physical X Y z W u k t) :
    Physical X Y z W u g s := by rwa [log,phys]

theorem block_site (i : Separation.Index B.model.T) (j : Fin ((terminal B).cell i).width) :
    (separatedTile B.graph B.model.T B.model.w i).loc j ∈ Separation.sites B.model.T i := by
  cases i with
  | inl P => exact ((triOrder P.val).sites_iff (P := P) _).mpr ⟨(pagePair j).1,rfl⟩
  | inr e => exact single_site e j

include p ref hm c ok hv in
/-- Each physical site reads its own part of the terminal cell.
No other site of this cell needs to be queried by the physical reader. -/
theorem terminal_block (i : Separation.Index B.model.T) :
    Physical (A.graph.slots (A.graph.double M) false v) (starSlots (answer x v) false)
      (R.signs x v false) (Y i) (incidence rep R Y x i)
      ((Separation.block B.model.T i).image (fun e => Fin.castAdd 2 (rep.edge e)))
      (@Finset.filter _ (fun j => (separatedTile B.graph B.model.T B.model.w i).loc j = v)
        (fun _ => decEq _ _) univ) := by
  by_cases seen : v ∈ Separation.sites B.model.T i
  · cases i with
    | inl P =>
      obtain ⟨a,rfl⟩ := ((triOrder P.val).sites_iff (P := P) v).mp seen
      refine physical_eq rfl (page_positions P a) ?_
      refine R.physical_slot hm c ok hv (p.page_count ref P a)
        (fun b => pagePair.symm (a,b)) ?_ (fun _ => rfl) ?_
      · exact fun _ _ e => congrArg Prod.snd (pagePair.symm.injective e)
      intro b
      change pageIncidence rep P R Y x (pagePair.symm (a,b)) = _
      rw [pageIncidence,pagePair.apply_symm_apply]
    | inr e =>
      have hit : ∃ a : Fin 2, edgeEnd B.graph e.val a = v := by
        rw [Separation.sites,Separation.block,singleton_biUnion,mem_insert,mem_singleton] at seen
        exact seen.elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩)
      obtain ⟨a,rfl⟩ := hit
      have one : (Separation.block B.model.T (.inr e)).image (fun d => Fin.castAdd 2 (rep.edge d)) =
          {Fin.castAdd 2 (rep.edge e.val)} := by rw [Separation.block,image_singleton]
      refine physical_eq one (single_positions e.val a) ?_
      refine R.physical_edge hm c ok hv ?_ (congrFun (single_label e ref) a) rfl
      rw [← p.coordinates.2.1,edgeEnd]
      split <;> simp
  refine physical_eq (t := ∅) rfl ?_ ?_
  · refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    exact seen (((@mem_filter _ (fun j => (separatedTile B.graph B.model.T B.model.w i).loc j = v) (fun _ => decEq _ _) _ _).mp hj).2 ▸ block_site i j)
  refine R.physical_missing hm c ok hv ?_
  intro a ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  refine ⟨rep.edge d,rfl,?_⟩
  rw [← p.coordinates.2.1]
  intro hit
  apply seen
  exact mem_biUnion.mpr ⟨d,hd,by simpa only [mem_insert,mem_singleton,eq_comm] using hit⟩

end TriangleFree.Forest.Stage.BookPath

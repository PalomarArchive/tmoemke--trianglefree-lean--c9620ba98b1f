-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Dispatch
public import BitMatch.QuerySpec
public import BitMatch.Screen
meta import BitMatch.Dispatch
meta import BitMatch.QuerySpec
meta import BitMatch.Screen

@[expose] public section

/-! Boundary cases for the specification and small checks on the computed reductions. -/
namespace BitMatch.Regression
open TriangleFree

def isolated (n : ℕ) : Graph n 0 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def triangle : Graph 3 3 where
  edge := ![(0,1),(0,2),(1,2)]
  ordered := by decide
  simple := by unfold Function.Injective; decide

def cycle : Graph 4 4 where
  edge := ![(0,1),(1,2),(2,3),(0,3)]
  ordered := by decide
  simple := by unfold Function.Injective; decide

private theorem covers {m : ℕ} (G : Graph m m) (M : Word m) (h : G.Factor M) :
    M = fun _ => true := by
  have he : (List.ofFn M).count true = (List.ofFn M).length := by
    rw [List.length_ofFn]
    exact (Outer.factor_iff_count G M h.1).mp h
  exact funext fun i => (List.count_eq_length.mp he _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).symm

variable {f : List Bool → List Bool} (hf : Solves f)
include hf

theorem empty_graph : f (true :: instanceBits (isolated 0) 0) = [true] := by
  rcases (hf (isolated 0) 0).2 with ⟨M,he,_⟩ | ⟨_,hn⟩
  · simpa only [List.ofFn_zero] using he
  · exact (hn ⟨_,(isolated 0).empty_feasible,fun i => Fin.elim0 i⟩).elim

theorem single_vertex : f (true :: instanceBits (isolated 1) 0) = [false] := by
  rcases (hf (isolated 1) 0).2 with ⟨M,_,hm,_⟩ | ⟨he,_⟩
  · have := (Outer.factor_iff_count _ _ hm.1).mp hm
    simp at this
  · exact he

theorem triangle_infeasible (w : Vec 3) : f (true :: instanceBits triangle w) = [false] := by
  rcases (hf triangle w).2 with ⟨M,_,hm,_⟩ | ⟨he,_⟩
  · rw [covers triangle M hm] at hm
    have bad : true = false := hm.1.2 0 1 2 ⟨rfl,rfl,rfl⟩ rfl rfl
    contradiction
  · exact he

theorem negative_cycle :
    f (true :: instanceBits cycle (fun _ => -1/3)) = [true,true,true,true,true] := by
  rcases (hf cycle (fun _ => -1/3)).2 with ⟨M,he,hm,_⟩ | ⟨_,hn⟩
  · rw [he,covers cycle M hm,List.ofFn_const]; rfl
  · apply (hn _).elim
    refine ⟨fun _ => true,?_⟩
    have deg : ∀ i, cycle.degree (fun _ => true) i = 2 := by
      simp only [Fin.forall_fin_succ,Graph.degree,value,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
      norm_num [Graph.incidence,cycle,bit,Fin.succ]
    refine ⟨⟨fun i => (deg i).le,?_⟩,deg⟩
    unfold Graph.Triangle
    decide

open BitMatch.Scan
#guard triangles (0,[],[],[]) = []
#guard tipsOK (0,[],[],[])
#guard groups (0,[],[],[])
#guard triangles (3,[(0,1),(1,2),(0,2)],[true,true,true],[]) = [[0,1,2]]
#guard triangles (3,[(0,1),(1,2),(0,2)],[true,true,false],[]) = []
#guard triangles (3,[(0,1),(1,2),(0,2)],[true,true,false],[(0,[2],[],false,false,[])]) = [[0,1,2]]
def pathSquare (k : ℕ) : Input :=
  let es := (List.range (k+1)).map (fun i => (i,i+1)) ++
    (List.range k).map (fun i => (i,i+2))
  (k+2, es, List.replicate es.length true,[])
#guard !(groups (pathSquare 19))
#guard tipsOK (pathSquare 20)
-- A square with k triangles has k+2 vertices. The record is empty.
#guard groups (pathSquare 11)
#guard !(groups (pathSquare 12))
#guard !(groups (pathSquare 20))
def diamond (k : ℕ) : Input :=
  (4,[(0,1),(0,2),(1,2),(0,3),(1,3)],List.replicate 5 true,
    (List.range k).map fun i => (i,[],[],false,false,[]))
#guard groups (diamond 3)
#guard !(groups (diamond 4))
end BitMatch.Regression

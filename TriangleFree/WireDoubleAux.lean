-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireEdge
public import TriangleFree.WireSum

@[expose] public section

/-! The two physical copies have disjoint vertex names. The second
copy uses unpriced ordinary edges, and each set of vertical edges
supplies one distinguishable slack bit to both copies. -/
namespace TriangleFree.Wiring.Panel
open Finset Forest.Tag
variable {n m : ℕ} (P : Panel n) (G : Graph n m)

def liftLeft : Panel (n+n) where
  I := P.I
  cell := P.cell
  mate := P.mate
  inv := P.inv
  loc := fun i j => (P.loc i j).map (Fin.castAdd n)
  free := by
    intro i j v h
    cases he : P.loc i j with
    | none => simp [he] at h
    | some u => exact P.free i j u he

theorem liftLeft_load (X : P.State) (v : Fin n) :
    P.liftLeft.load X (Fin.castAdd n v) = P.load X v := by
  unfold load
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (if (P.loc i j).map (Fin.castAdd n) = some (Fin.castAdd n v) then bit (X i j) else 0)
    = (if P.loc i j = some v then bit (X i j) else 0)
  cases P.loc i j <;> simp

theorem liftLeft_zero (X : P.State) (v : Fin n) :
    P.liftLeft.load X (Fin.natAdd n v) = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  change (if (P.loc i j).map (Fin.castAdd n) = some (Fin.natAdd n v) then bit (X i j) else 0) = 0
  cases P.loc i j <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,slots_ne,reduceCtorEq,↓reduceIte]

def copyEdges : Panel (n+n) :=
  edges (fun e => Fin.natAdd n (G.edge e).1) (fun e => Fin.natAdd n (G.edge e).2)
    (fun _ => 0)

def copyState (M : Word m) : (copyEdges G).State :=
  edgeState (fun e => Fin.natAdd n (G.edge e).1) (fun e => Fin.natAdd n (G.edge e).2)
    (fun _ => 0) M

theorem copy_valid (M : Word m) : (copyEdges G).Valid (copyState G M) :=
  edge_valid _ _ _ _

theorem copy_zero (M : Word m) (v : Fin n) :
    (copyEdges G).load (copyState G M) (Fin.castAdd n v) = 0 := by
  have ne (u : Fin n) : Fin.natAdd n u ≠ Fin.castAdd n v := (slots_ne v u).symm
  simp only [copyEdges,copyState,edge_load,ne,↓reduceIte,add_zero,sum_const_zero]

theorem copy_load (M : Word m) (v : Fin n) :
    (copyEdges G).load (copyState G M) (Fin.natAdd n v) = G.degree M v := by
  simp only [copyEdges,copyState,edge_load,Graph.degree,value]
  refine sum_congr rfl fun e _ => ?_
  simp only [Fin.natAdd_inj,Graph.incidence]
  by_cases h : (G.edge e).1 = v
  · subst v
    simp [(G.ordered e).ne.symm]
  simp [h]

def slackEdges (n : ℕ) : Panel (n+n) :=
  edges (Fin.castAdd n) (Fin.natAdd n) (fun _ => 0)

def slackState (a : Word n) : (slackEdges n).State :=
  edgeState (Fin.castAdd n) (Fin.natAdd n) (fun _ => 0) a

theorem slack_valid (a : Word n) : (slackEdges n).Valid (slackState a) :=
  edge_valid _ _ _ _

theorem slack_load_left (a : Word n) (v : Fin n) :
    (slackEdges n).load (slackState a) (Fin.castAdd n v) = bit (a v) := by
  have ne (u : Fin n) : Fin.natAdd n u ≠ Fin.castAdd n v := (slots_ne v u).symm
  simp only [slackEdges,slackState,edge_load,ne,↓reduceIte,add_zero,Fin.castAdd_inj,sum_ite_eq',mem_univ]

theorem slack_load_right (a : Word n) (v : Fin n) :
    (slackEdges n).load (slackState a) (Fin.natAdd n v) = bit (a v) := by
  simp only [slackEdges,slackState,edge_load,slots_ne,↓reduceIte,zero_add,Fin.natAdd_inj,sum_ite_eq',mem_univ]

theorem unpriced_edges {ι : Type} [Fintype ι] (s t : ι → Fin n)
    (A : (edges s t (fun _ => 0)).State) : (edges s t (fun _ => 0)).score A = 0 := by
  apply sum_eq_zero
  intro i _
  change (0 : ℚ) * bit (A i (0 : Fin 2)) = 0
  exact zero_mul _

end TriangleFree.Wiring.Panel

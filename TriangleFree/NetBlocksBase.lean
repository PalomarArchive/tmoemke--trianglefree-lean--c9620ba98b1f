-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarScreen
public import TriangleFree.SignReplay

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical

variable {n m : ℕ} (G : Graph n m)

noncomputable def block (b : Bool) (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) :
    Finset (DLink n m) :=
  univ.filter fun e => match e with
    | .inl (a,i) => a = b ∧ Link R A (G.edge i).1 (G.edge i).2
    | .inr _ => False

theorem block_mem (b : Bool) (R : Fin n → Fin n → Prop) (A : Finset (Fin n))
    (a : Bool) (i : Fin m) :
    Sum.inl (a,i) ∈ G.block b R A ↔ a = b ∧ Link R A (G.edge i).1 (G.edge i).2 := by
  simp [block]

theorem block_slack (b : Bool) (R : Fin n → Fin n → Prop) (A : Finset (Fin n))
    (v : Fin n) (t : Fin 2) : Sum.inr (v,t) ∉ G.block b R A := by
  simp [block]

noncomputable def partitionNet (M N : DoubleWord n m) (e : DLink n m) :
    Finset (DLink n m) :=
  match e with
  | .inr p => {Sum.inr p}
  | .inl (b,i) =>
    let R := G.unionAdj (side M b) (side N b)
    if h : ∃ A, Tri R A ∧ Link R A (G.edge i).1 (G.edge i).2 then
      G.block b R h.choose
    else {Sum.inl (b,i)}

end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireSepTile
public import TriangleFree.ProbeTriangleEncode

@[expose] public section

namespace TriangleFree.Wiring
open Finset TriangleGate Forest.Model
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {K : G.Page}

/-- Three edge labels, indexed by the opposite vertex. -/
structure TriOrder (K : G.Page) where
  u : Fin 3 → Fin n
  e : Fin 3 → Fin m
  frame : Frame K (u 0) (u 1) (u 2) (e 0) (e 1) (e 2)

theorem triOrder_exists (K : G.Page) : Nonempty (TriOrder K) := by
  obtain ⟨a,b,c,⟨ab,ac,bc⟩,eq⟩ := K.property
  let u : Fin 3 → Fin n := fun i =>
    if i = 0 then (G.edge c).2 else if i = 1 then (G.edge a).2 else (G.edge a).1
  let e : Fin 3 → Fin m := fun i => if i = 0 then a else if i = 1 then b else c
  refine ⟨u,e,?_,?_,?_,eq⟩
  · exact (G.links_edge a).symm
  · change G.Links b (G.edge c).2 (G.edge a).1
    rw [ab,← bc]
    exact (G.links_edge b).symm
  · change G.Links c (G.edge c).2 (G.edge a).2
    rw [ac]
    exact (G.links_edge c).symm

noncomputable def triOrder (K : G.Page) : TriOrder K := Classical.choice (triOrder_exists K)

namespace TriOrder
variable (q : TriOrder K)

theorem edge_ne : q.e 0 ≠ q.e 1 ∧ q.e 0 ≠ q.e 2 ∧ q.e 1 ≠ q.e 2 :=
  ⟨q.frame.E.symm.apart q.frame.F.symm q.frame.H.ne.symm,
   q.frame.E.apart q.frame.H.symm q.frame.F.ne.symm,
   q.frame.F.apart q.frame.H q.frame.E.ne.symm⟩

theorem proper_iff (X : Word m) :
    Proper (X ∘ q.e) ↔ ¬∀ e ∈ K.val, X e = true := by
  simp only [q.frame.eq,forall_mem_insert,mem_singleton,forall_eq,Proper,Function.comp_apply]
  cases X (q.e 0) <;> cases X (q.e 1) <;> cases X (q.e 2) <;> decide

theorem extend (Z : Word 3) : ∃ X : Word m, X ∘ q.e = Z ∧ ∀ e ∉ K.val, X e = false := by
  obtain ⟨h01,h02,h12⟩ := q.edge_ne
  refine ⟨fun i => if i = q.e 0 then Z 0 else if i = q.e 1 then Z 1 else
    if i = q.e 2 then Z 2 else false,?_,?_⟩
  · funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [h01.symm,h02.symm,h12.symm]
  · intro i hi
    simp [q.frame.eq] at hi
    simp [hi]

theorem local_value (w : Vec m) (X : Word m) :
    value (w ∘ q.e) (X ∘ q.e) = ∑ e ∈ K.val, w e * bit (X e) := by
  obtain ⟨h01,h02,h12⟩ := q.edge_ne
  rw [value,Fin.sum_univ_three,q.frame.eq,sum_insert (by simp [h01,h02]),sum_pair h12]
  simp [add_assoc]

theorem local_prices (v : Fin n) (i : Fin 3) :
    prices (G.incidence v ∘ q.e) i = if q.u i = v then 1 else 0 := by
  unfold prices
  simp only [Function.comp_apply,← countAt_cast,countAt_link q.frame.E,
    countAt_link q.frame.F,countAt_link q.frame.H]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [countAt_link q.frame.E,countAt_link q.frame.F,countAt_link q.frame.H] <;>
    push_cast <;> split_ifs <;> norm_num

end TriOrder
end TriangleFree.Wiring

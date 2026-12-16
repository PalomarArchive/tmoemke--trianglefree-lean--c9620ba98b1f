-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchMiddle
public import TriangleFree.BranchTheorem

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

variable {V : Finset (Fin n)} {W B L : ℚ}

noncomputable def fill (P : Model G β) (V : Finset (Fin n)) (x : Word m × β) : Word m × β :=
  (fun t => if t ∈ P.treeEdges V then true else x.1 t, x.2)

def ClearPath (P : Model G β) (V : Finset (Fin n)) (x : Word m × β) : Prop :=
  (∀ t ∈ P.treeEdges V, x.1 t = false) ∧ G.Avoids P.T (P.fill V x).1

theorem edge_inside (h : G.Links e i j) (g : P.Eligible e) (hi : i ∈ V) (hj : j ∈ V) :
    e ∈ P.treeEdges V := by
  rw [mem_treeEdges]
  rcases h with h|h <;> simp [h,g,hi,hj]

theorem Route.good (r : P.Route i j V W B L) (l : P.Laws) (c : P.ClearPath V x) :
    P.GoodPair x i j := by
  constructor
  · intro e h g
    have mem := edge_inside h g r.first r.last
    refine ⟨c.1 e mem,?_⟩
    intro K hk sel
    apply c.2 K hk
    intro t ht
    by_cases inside : t ∈ P.treeEdges V
    · simp [fill,inside]
    have ne : t ≠ e := fun eq => inside (eq.symm ▸ mem)
    simpa [fill,inside,put_of_ne ne] using sel t ht
  · intro u a b e f g he hf hg K hk eq
    have hu := r.middle l hg.ne a b
    obtain ⟨e',h',ge⟩ := a
    obtain ⟨f',h'',gf⟩ := b
    obtain rfl := he.unique h'
    obtain rfl := hf.unique h''
    by_contra xg
    apply c.2 K hk
    intro t ht
    simp only [eq,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · simp [fill,edge_inside he ge r.first hu]
    · simp [fill,edge_inside hf gf hu r.last]
    · simp [fill,Bool.eq_true_of_not_eq_false xg]

theorem Tree.clear_bound (tree : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route i j V W B L) (sub : V ⊆ U) (hx : P.Valid (holes U i j) x)
    (c : P.ClearPath V x) : P.pay x + W ≤ P.opt (del U) + P.loss V := by
  have bound := (tree.settled l ev).safe i (sub r.first) j (sub r.last) x hx (r.good l c)
  unfold extra at bound
  linarith only [bound,(r.exact_loss l).2.1]

end TriangleFree.Forest.Model

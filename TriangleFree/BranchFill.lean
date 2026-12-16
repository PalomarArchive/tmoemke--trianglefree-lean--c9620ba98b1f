-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchEdges
public import TriangleFree.BranchPath

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

variable {V : Finset (Fin n)} {W B L : ℚ}

theorem Tip.fill_eq (t : P.Tip U i p e) (x : Word m × β) :
    P.fill U x = P.fill (U.erase i) (put x.1 e true,x.2) := by
  refine Prod.ext ?_ rfl
  funext u
  by_cases ne : u = e
  · subst u
    simp [fill,t.edge_mem,put]
  simp [fill,t.treeEdges_eq,put_of_ne ne,ne]

theorem Route.insert_good (r : P.Route i j V W B L) (l : P.Laws)
    (hx : P.Valid (holes V i j) x) (g : P.GoodPair x i j) :
    (∀ t ∈ P.treeEdges V, x.1 t = false) ∧
    P.Valid 0 (P.fill V x) ∧ P.pay (P.fill V x) = P.pay x + W := by
  induction r generalizing x with
  | point i =>
    have none := P.treeEdges_singleton i
    rw [holes,del_single,sub_self] at hx
    simpa [fill,none] using hx
  | @step i p j V W B L e h good out tail ih =>
    have t := tail.head_tip l h good out
    have ne : i ≠ j := fun eq => out (eq.symm ▸ tail.last)
    obtain ⟨hy,pay,g'⟩ := t.safe_insert hx g ne
    rw [erase_insert out] at hy
    obtain ⟨miss,hz,pay'⟩ := ih hy g'
    rw [t.fill_eq,erase_insert out]
    refine ⟨?_,hz,by rw [pay',pay,add_assoc]⟩
    intro f hf
    rw [t.treeEdges_eq,erase_insert out] at hf
    rcases mem_insert.mp hf with rfl|hf
    · by_cases eq : p = j
      · subst j
        exact (g.1 _ h good).1
      · exact h.symm.absent (t.parent_free hx eq)
    · have ef : e ∉ P.treeEdges V := by simpa [erase_insert out] using t.edge_out
      have fe : f ≠ e := fun eq => ef (eq ▸ hf)
      simpa only [put_of_ne fe] using miss f hf

theorem Route.clear_iff (r : P.Route i j V W B L) (l : P.Laws) (sub : V ⊆ U)
    (hx : P.Valid (holes U i j) x) : P.ClearPath V x ↔ P.GoodPair x i j := by
  refine ⟨r.good l,fun g => ?_⟩
  have small : P.Valid (holes V i j) x := by
    apply P.valid_down hx
    intro v
    have le : del V v ≤ del U v := by
      by_cases h : v ∈ V
      · simp [del,h,sub h]
      · simpa [del,h] using del_nonneg U v
    simp only [holes,Pi.sub_apply]
    linarith
  obtain ⟨miss,valid,_⟩ := r.insert_good l small g
  exact ⟨miss,valid.1⟩

end TriangleFree.Forest.Model

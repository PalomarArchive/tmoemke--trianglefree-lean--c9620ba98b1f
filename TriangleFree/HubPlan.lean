-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubSpine
public import TriangleFree.HubPrice
public import TriangleFree.HubLeaves
public import TriangleFree.AssignLength

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}

structure HubPlan (P : Model G β) (S T : Finset (Fin n)) (a b : Fin n) (d : Fin m)
    (own : Fin m → Fin n) : Prop where
  core : P.Spine S
  trimmed : T = P.hubs S a b
  first : a ∈ S
  second : b ∈ S
  edge : G.Links d b a
  strong : P.Strong d
  zero : ∀ e ∈ P.treeEdges S, ¬ G.Links e a b → P.rebate (G.edge e).1 (G.edge e).2 = 0
  tree : P.Tree T
  owner : P.Assigns T a b own
  rate : ∀ v ∈ S, P.assigned T own v = P.z v - (if v = a then P.rebate a b else 0)

theorem HubPlan.sub (R : P.HubPlan S T a b d own) : S ⊆ T := by
  rw [R.trimmed]
  exact P.sub_hubs S a b

theorem HubPlan.ab (R : P.HubPlan S T a b d own) : P.Adj a b :=
  ⟨d,R.edge.symm,P.strong_eligible R.strong⟩

theorem HubPlan.kept (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) : P.Kept S a b e := by
  by_cases old : e ∈ P.treeEdges S
  · exact R.core.kept l ev R.first R.edge R.strong old
  rw [R.trimmed] at he
  exact (R.core.new_edge l he old).1

theorem Spine.plan (s : P.Spine S) (l : P.Laws) :
    ∃ T a b d own, P.HubPlan S T a b d own := by
  classical
  obtain ⟨a,b,d,ha,hb,edge,strong,zero⟩ := s.prices l
  let T := P.hubs S a b
  have hd : d ∈ P.treeEdges T :=
    edge_inside edge (P.strong_eligible strong) (P.sub_hubs S a b hb) (P.sub_hubs S a b ha)
  have pick : ∀ e, ∃ v, e ∈ P.treeEdges T →
      (v = a ∧ e = d) ∨ (¬G.Links e a b ∧ v ∉ S ∧ ∃ p, P.Tip T v p e) ∨
        P.rebate (G.edge e).1 (G.edge e).2 = 0 := by
    intro e
    by_cases eq : e = d
    · exact ⟨a,fun _ => .inl ⟨rfl,eq⟩⟩
    have no : ¬ G.Links e a b := fun h => eq (h.unique edge.symm)
    by_cases old : e ∈ P.treeEdges S
    · exact ⟨a,fun _ => .inr (.inr (zero _ old no))⟩
    by_cases mem : e ∈ P.treeEdges T
    · obtain ⟨_,_,k,p,out,_,t⟩ := s.new_edge l mem old
      exact ⟨k,fun _ => .inr (.inl ⟨no,out,p,t⟩)⟩
    exact ⟨a,fun h => (mem h).elim⟩
  choose own spec using pick
  have o : P.Assigns T a b own := by
    intro e he
    rcases spec e he with ⟨eq,rfl⟩|⟨no,_,t⟩|z
    · exact .inr (.inl ⟨eq,edge.symm⟩)
    · exact .inl ⟨no,t⟩
    · exact .inr (.inr z)
  refine ⟨T,a,b,d,own,s,rfl,ha,hb,edge,strong,zero,s.hubs_tree l a b,o,?_⟩
  intro v hv
  unfold assigned
  congr 1
  rw [sum_filter,sum_eq_single_of_mem d hd]
  · rw [P.link_rebate edge.symm]
    rcases spec d hd with ⟨eq,_⟩|⟨no,_⟩|z
    · simp [eq,eq_comm]
    · exact (no edge.symm).elim
    · rw [P.link_rebate edge.symm] at z
      simp [z]
  · intro e he ne
    rcases spec e he with ⟨_,eq⟩|⟨_,out,_⟩|z
    · exact (ne eq).elim
    · have diff : own e ≠ v := fun eq => out (eq.symm ▸ hv)
      simp [diff]
    · simp [z]

end TriangleFree.Forest.Model

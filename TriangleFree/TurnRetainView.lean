-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetain
public import TriangleFree.TurnViewPage

@[expose] public section

namespace TriangleFree.Graph.TurnRule
open Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {T : Finset G.Page}
    {P Q : G.Page} {K : TurnKey n m} {i j : Fin m} {v : Fin n} {R : G.TurnRule M}
variable {x : Transcript n m}

/-- On a visible page the prescribed turn comes from the same
component view at both ends of all three edges. -/
theorem Protects.report (prot : R.Protects T) (hp : P ∈ T)
    (ok : G.starOK x) (feas : G.Feasible (reported x))
    (vis : ∀ i ∈ P.val, M i = true ∨ reported x i = true) :
    ∃ i ∈ P.val, ∃ j ∈ P.val, M i = false ∧ reported x i = true ∧
      M j = true ∧ reported x j = false ∧ ∃ v ∈ P.sites, ∃ K ∈ G.views M x v, R.pair K v i j := by
  obtain ⟨K,sub,seen⟩ := G.page_view P vis
  have eq (i) (hi : i ∈ P.val) : reported K.2 i = reported x i :=
    G.view_report ok (seen i hi).1 (sub hi)
  have legal : G.Feasible (reported K.2) := by
    obtain ⟨i,j,k,_,memb⟩ := P.property
    exact G.view_feasible feas (seen i (by simp [memb])).1
  obtain ⟨i,hi,j,hj,b0,b1,r1,r0,v,act⟩ :=
    prot P hp K legal sub (fun i hi => by rw [eq i hi]; exact vis i hi)
  refine ⟨i,hi,j,hj,b0,(eq i hi).symm.trans b1,r1,(eq j hj).symm.trans r0,v,?_,K,?_,act⟩
  · rcases (R.valid K v i j act).2.1 with h|h
    · exact h ▸ (P.sites_of_mem hi).1
    · exact h ▸ (P.sites_of_mem hi).2
  rcases (R.valid K v i j act).2.1 with h|h
  · exact h ▸ (seen i hi).1
  · exact h ▸ (seen i hi).2

theorem Protects.report_tags {E : Type} (prot : R.Protects T) (hp : P ∈ T)
    (ok : G.starOK x) (feas : G.Feasible (reported x)) (t : Fin m → E)
    (same : ∀ i ∈ P.val, ∀ j ∈ P.val, ∀ v K, K ∈ G.views M x v → R.pair K v i j → t i = t j) :
    Wiring.TurnProtects P M (reported x) t := by
  intro vis
  obtain ⟨i,hi,j,hj,b0,b1,r1,r0,v,_,K,hK,act⟩ := prot.report hp ok feas vis
  exact ⟨i,hi,j,hj,b0,b1,r1,r0,same i hi j hj v K hK act⟩

end TriangleFree.Graph.TurnRule

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainView
public import TriangleFree.BookTerminal

@[expose] public section

namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {R : A.graph.TurnRule M} {x : Transcript n A.edges}
    (p : BookPath A B r rep)
include p

theorem retained_disjoint :
    ∀ P ∈ B.model.T.image rep.page, ∀ Q ∈ B.model.T.image rep.page,
      P ≠ Q → Disjoint P.val Q.val := by
  intro P hp Q hq ne
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hq
  have dis := p.chain.2 P hP Q hQ (fun eq => ne (congrArg rep.page eq))
  rw [rep.edges P hP,rep.edges Q hQ]
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨i,ih,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj,eq⟩ := mem_image.mp hj
  exact disjoint_left.mp dis ih (p.coordinates.1 eq ▸ hj)

theorem retained_turns (hm : A.graph.Feasible M) :
    ∃ R : A.graph.TurnRule M, R.Protects (B.model.T.image rep.page) :=
  TurnRule.retained hm p.retained_disjoint

theorem retained_augment (hm : A.graph.Feasible M)
    (away : ∀ K v i j, R.pair K v i j → ∀ e, rep.edge e ≠ i) :
    ∃ R' : A.graph.TurnRule M, R'.Protects (B.model.T.image rep.page) ∧
      ∀ K v i j, R.pair K v i j → R'.pair K v i j := by
  have dis : R.Outside (B.model.T.image rep.page) := by
    intro K v i j h P hp hi
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
    rw [rep.edges P hP] at hi
    obtain ⟨e,_,eq⟩ := mem_image.mp hi
    exact away K v i j h e eq
  exact ⟨_,TurnRule.augment_protects hm p.retained_disjoint dis,
    fun _ _ _ _ h => TurnRule.augmented p.retained_disjoint dis h⟩

/-- Trail tags use terminal-stage edge names. The prescribed turns
are read on the original graph, independently of terminal renumbering. -/
theorem retained_tags {E : Type} {P : B.graph.Page}
    (prot : R.Protects (B.model.T.image rep.page)) (hp : P ∈ B.model.T)
    (ok : A.graph.starOK x) (feas : A.graph.Feasible (reported x)) (t : Fin B.edges → E)
    (same : ∀ i ∈ P.val, ∀ j ∈ P.val, ∀ v K,
      K ∈ A.graph.views M x v → R.pair K v (rep.edge i) (rep.edge j) → t i = t j) :
    Wiring.TurnProtects P (M ∘ rep.edge) (reported x ∘ rep.edge) t := by
  intro vis
  have eq := p.coordinates.2.2.2.2.1 P
  have active : ∀ i ∈ (rep.page P).val, M i = true ∨ reported x i = true := by
    rw [eq]
    intro i hi
    obtain ⟨j,jh,rfl⟩ := mem_image.mp hi
    exact vis j jh
  obtain ⟨i,hi,j,hj,b0,b1,r1,r0,v,_,K,hK,turn⟩ :=
    prot.report (mem_image_of_mem rep.page hp) ok feas active
  rw [eq] at hi hj
  obtain ⟨i,ih,rfl⟩ := mem_image.mp hi
  obtain ⟨j,jh,rfl⟩ := mem_image.mp hj
  exact ⟨i,ih,j,jh,b0,b1,r1,r0,same i ih j jh v K hK turn⟩

end TriangleFree.Forest.Stage.BookPath

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnSinglePay
public import TriangleFree.TurnMotion
public import TriangleFree.WireSepCredit
public import TriangleFree.BookTerminal

@[expose] public section

/-! Ordinary terminal edges read the two physical star signs directly.
The signs agree with the wire prescription on each completed chart
sharing the corresponding vertex, and one trail pays the original weight. -/
namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {x y z : Transcript n A.edges} {U V U' V' : Finset (Fin n)}
    (p : BookPath A B r rep) (R : A.graph.TurnRule M)
    (e : ↥(Separation.ordinary B.model.T))

theorem single_site (j : Fin 2) :
    edgeEnd B.graph e.val j ∈ Separation.sites B.model.T (.inr e) := by
  rw [Separation.sites,Separation.block,singleton_biUnion]
  unfold edgeEnd
  split <;> simp

theorem single_label {Y : (separated B.graph B.model.T B.model.w).State}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y) :
    Y (.inr e) = (fun _ => M (rep.edge e.val)) := by
  have lab := single_load e.val _ (M ∘ rep.edge) (ref.load (.inr e))
  funext j
  change Fin 2 at j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact lab.1
  exact lab.2

include p

theorem single_credit (X : Word A.edges) :
    (∑ i, Separation.coeff B.model.T rep.edge A.model.w (.inr e) i *
      (bit (X i) - bit (M i))) =
      B.model.w e.val * (bit (X (rep.edge e.val)) - bit (M (rep.edge e.val))) := by
  rw [Separation.coeff_delta _ _ _ p.coordinates.1,p.coordinates.2.2.1]
  simp only [Separation.block,sum_singleton,Function.comp_apply,mul_sub]

omit p in
theorem single_pair (c : A.graph.Completed M U V x z) (d : A.graph.Completed M U' V' y z)
    (ok : A.graph.Admissible M z)
    (sites : Separation.sites B.model.T (.inr e) ⊆ A.graph.centers M (reported x) U V)
    (j : Fin 2) (hv : edgeEnd B.graph e.val j ∈ A.graph.centers M (reported y) U' V') :
    -(R.signs x (edgeEnd B.graph e.val j) false (Fin.castAdd 2 (rep.edge e.val)) : ℚ) =
    -(R.signs y (edgeEnd B.graph e.val j) false (Fin.castAdd 2 (rep.edge e.val)) : ℚ) := by
  rw [R.signs_same c ok (sites (single_site e j)),R.signs_same d ok hv]

theorem single_pay {Y : (separated B.graph B.model.T B.model.w).State}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (c : A.graph.Completed M U V x z) (ok : A.graph.Admissible M z)
    (sites : Separation.sites B.model.T (.inr e) ⊆ A.graph.centers M (reported x) U V) :
    ∃ (f g : Fin 1 → Fin 2) (I : Finset (Fin 1)),
      (∀ j, -(R.signs x (edgeEnd B.graph e.val j) false
        (Fin.castAdd 2 (rep.edge e.val)) : ℚ) = (Trails.net f g I {j} : ℚ)) ∧
      Trails.Pays f g I (edgeTile B.graph B.model.w e.val).cell.S (Y (.inr e))
        (edgeTile B.graph B.model.w e.val).cell.F
        (∑ i, Separation.coeff B.model.T rep.edge A.model.w (.inr e) i *
          (bit (reported x i) - bit (M i))) := by
  let i := rep.edge e.val
  let a := fun j => -R.signs x (edgeEnd B.graph e.val j) false (Fin.castAdd 2 i)
  have hl : (A.graph.edge i).1 ∈ A.graph.centers M (reported x) U V := by
    rw [← p.coordinates.2.1 e.val]
    exact sites (single_site e 0)
  have hr : (A.graph.edge i).2 ∈ A.graph.centers M (reported x) U V := by
    rw [← p.coordinates.2.1 e.val]
    exact sites (single_site e 1)
  have opp : a 0 = -a 1 := by
    simp only [a,edgeEnd,p.coordinates.2.1]
    exact congrArg Neg.neg (R.signs_edge (i := i) ok c c hl hr false)
  have size : |(a 0 : ℚ)| = |bit (reported x i) - bit (M i)| := by
    simp only [a,edgeEnd,p.coordinates.2.1,Int.cast_neg,abs_neg]
    exact R.edge_size (i := i) c ok hl (.inl rfl)
  obtain ⟨I,f,g,net,pay⟩ := twin_trails (B.model.w e.val) (M i) (reported x i) a opp size
  refine ⟨f,g,I,fun j => ?_,?_⟩
  · rw [← net j,Int.cast_neg]
  rw [p.single_credit e,single_label e ref]
  exact pay

/-- A single choice of trail witnesses pays the edge and balances the
two wires against all charts with the given common completion. -/
theorem single_common {Y : (separated B.graph B.model.T B.model.w).State}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (c : A.graph.Completed M U V x z) (ok : A.graph.Admissible M z)
    (sites : Separation.sites B.model.T (.inr e) ⊆ A.graph.centers M (reported x) U V) :
    ∃ (f g : Fin 1 → Fin 2) (I : Finset (Fin 1)),
      (∀ j, ∀ {y U' V'}, A.graph.Completed M U' V' y z →
        edgeEnd B.graph e.val j ∈ A.graph.centers M (reported y) U' V' →
        -(R.signs y (edgeEnd B.graph e.val j) false
          (Fin.castAdd 2 (rep.edge e.val)) : ℚ) = (Trails.net f g I {j} : ℚ)) ∧
      Trails.Pays f g I (edgeTile B.graph B.model.w e.val).cell.S (Y (.inr e))
        (edgeTile B.graph B.model.w e.val).cell.F
        (∑ i, Separation.coeff B.model.T rep.edge A.model.w (.inr e) i *
          (bit (reported x i) - bit (M i))) := by
  obtain ⟨f,g,I,net,pay⟩ := p.single_pay R e ref c ok sites
  refine ⟨f,g,I,?_,pay⟩
  intro j y U' V' d hv
  exact (single_pair (rep := rep) R e c d ok sites j hv).symm.trans (net j)

end TriangleFree.Forest.Stage.BookPath

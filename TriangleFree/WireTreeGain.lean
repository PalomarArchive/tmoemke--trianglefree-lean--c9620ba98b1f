-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeChosen
public import TriangleFree.WireGateRead

@[expose] public section

/-! Exact identification of the reassigned baseline at every reference
book. For a single feasible report the whole gate change pays the new
assignment. The latter estimate alone does not cover subfamilies of
trails or infeasible hybrids. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {S T : Finset (Fin n)} {M X : Word m} {c : β}
    {r t : G.Page → Fin m} {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}
    {J : P.BookGates T own a b} {A : J.panel.State}

theorem BookGates.Reads.reassigned_eq (read : J.Reads M A) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (hm : P.Valid 0 (M,c)) (pm : P.pay (M,c) = P.opt 0)
    (hr : P.Allocates T M r) (e : ↥(P.treeEdges T)) :
    P.reassigned T own a b M r (.inl e) = (J.gate e).F (J.row A e) := by
  rw [read.book_score R l ev hm pm e,quoted,reassigned]
  exact congrArg (_ + ·) (R.old_credit l ev hm pm e.property hr).symm

theorem HubPlan.reassigned_le (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X)
    (ht : P.Allocates T X t) (e : ↥(P.treeEdges T)) (gate : P.Gate T own a b e.val (projectAt G e.val))
    {B : Word (n+n)} (labels : P.Labels T e.val X B) :
    ParitySites.project (projectAt G e.val) B ∈ gate.S ∧
    P.reassigned T own a b X t (.inl e) ≤ gate.F (ParitySites.project (projectAt G e.val) B) := by
  obtain ⟨p,U,V,fit,price⟩ := R.select_book l ev cap avoid ht e.property
  obtain ⟨dom,le⟩ := gate.bound _ _ ((R.boundary_iff l ev e.property labels (p,U,V)).mpr fit)
  refine ⟨dom,le_trans ?_ le⟩
  simp only [pieceValue,reassigned]
  linarith only [price]

theorem BookGates.Reads.reassign_gain (read : J.Reads M A) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (hm : P.Valid 0 (M,c)) (pm : P.pay (M,c) = P.opt 0)
    (hr : P.Allocates T M r) (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X)
    (ht : P.Allocates T X t) (e : ↥(P.treeEdges T))
    {B : Word (n+n)} (labels : P.Labels T e.val X B) :
    ParitySites.project (projectAt G e.val) B ∈ (J.gate e).S ∧
    (∑ j, P.removedCoeff T own a b (.inl e) j * (bit (X j) - bit (M j))) +
      (∑ u, P.reassign T a b M X r t (.inl e) u) ≤
      (J.gate e).F (ParitySites.project (projectAt G e.val) B) - (J.gate e).F (J.row A e) := by
  obtain ⟨dom,le⟩ := R.reassigned_le l ev cap avoid ht e (J.gate e) labels
  rw [reassign_delta own a b l hr.partners ht.partners,read.reassigned_eq R l ev hm pm hr]
  exact ⟨dom,sub_le_sub le le_rfl⟩

end TriangleFree.Forest.Model

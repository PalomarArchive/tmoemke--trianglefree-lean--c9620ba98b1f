-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPagePayment
public import TriangleFree.TurnSingle

@[expose] public section

namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring TurnPath Query
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {R : A.graph.TurnRule M} {x y z : Transcript n A.edges}
    {U V : Finset (Fin n)} (p : BookPath A B r rep)

noncomputable abbrev terminal (B : Stage n) := separated B.graph B.model.T B.model.w

noncomputable def incidence (rep : A.model.Replacement B.model) (R : A.graph.TurnRule M)
    (Y : (terminal B).State) (x : Transcript n A.edges) :
    ∀ i : Separation.Index B.model.T, Vec ((terminal B).cell i).width
  | .inl P => pageIncidence rep P R Y x
  | .inr e => fun j => (R.signs x (edgeEnd B.graph e.val j) false
      (Fin.castAdd 2 (rep.edge e.val)) : ℚ)

/-- A fixed vector on a single cell pays the assigned credit by
a decomposition independent of the subcollection tested. -/
def Receipt (C : Cell) (W : Word C.width) (u : Vec C.width) (a : ℚ) : Prop :=
  ∃ (k : ℕ) (I : Finset (Fin k)) (f g : Fin k → Fin C.width),
    (∀ j, u j = (Trails.net f g I {j} : ℚ)) ∧ Trails.Pays f g I C.S W C.F a

variable {Y : (separated B.graph B.model.T B.model.w).State}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page))
variable (hm : A.graph.Feasible M) (i : Separation.Index B.model.T)
    (c : A.graph.Completed M U V x z) (ok : A.graph.Admissible M z)
    (sites : Separation.sites B.model.T i ⊆ A.graph.centers M (reported x) U V)

include p ref prot c ok sites hm in
theorem terminal_receipt :
    Receipt ((terminal B).cell i) (Y i) (-incidence rep R Y x i)
      (∑ e, Separation.coeff B.model.T rep.edge A.model.w i e *
        (bit (reported x e) - bit (M e))) := by
  cases i with
  | inl P =>
    obtain ⟨f,g,I,net,pay⟩ := p.page_payment P hm c ok sites ref prot
    exact ⟨_,I,f,g,net,pay⟩
  | inr e =>
    obtain ⟨f,g,I,net,pay⟩ := p.single_pay R e ref c ok sites
    exact ⟨_,I,f,g,net,pay⟩

include c ok sites in
theorem terminal_joint {U' V' : Finset (Fin n)} (j : Fin ((terminal B).cell i).width)
    (other : A.graph.Completed M U' V' y z)
    (hit : (separatedTile B.graph B.model.T B.model.w i).loc j ∈
      A.graph.centers M (reported y) U' V') :
    incidence rep R Y x i j = incidence rep R Y y i j := by
  cases i with
  | inl P => exact page_incidence_joint P c ok sites j other hit
  | inr e => exact neg_injective (single_pair (rep := rep) R e c other ok sites j hit)

end TriangleFree.Forest.Stage.BookPath

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainPath
public import TriangleFree.WireSepCredit

@[expose] public section

namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {R : A.graph.TurnRule M} {x : Transcript n A.edges}
    (p : BookPath A B r rep)
include p

/-- At each terminal triangle, the assigned change of the original
edge weights is paid once the tags respect the prescribed turns and
have the indicated exposed ends and one-trail load identities. -/
theorem retained_pay {E : Type} [DecidableEq E] (P : ↥B.model.T)
    {Y : (separated B.graph B.model.T B.model.w).State} {Z : Word 6}
    {t : Fin B.edges → E} {s : Fin 6 → E} {f g : E → Fin 6} {I : Finset E}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page))
    (ok : A.graph.starOK x) (feas : A.graph.Feasible (reported x))
    (same : ∀ i ∈ P.val.val, ∀ j ∈ P.val.val, ∀ v K,
      K ∈ A.graph.views M x v → R.pair K v (rep.edge i) (rep.edge j) → t i = t j)
    (cover : ∀ i ∈ P.val.val, M (rep.edge i) ≠ reported x (rep.edge i) → t i ∈ I)
    (each : ∀ h ∈ I, ∀ i, (∑ j, if (pageTile B.graph B.model.w P.val).loc j = i then
      bit (blend (Y (.inl P)) Z s {h} j) else 0) = ∑ e ∈ P.val.val,
        B.graph.incidence i e * bit (blend (M ∘ rep.edge) (reported x ∘ rep.edge) t {h} e))
    (ends : ∀ h ∈ I, ∀ i, (s i = h ∧ Y (.inl P) i ≠ Z i) ↔
      (i = f h ∨ i = g h) ∧ f h ≠ g h) :
    Trails.Pays f g I (pageTile B.graph B.model.w P.val).cell.S (Y (.inl P))
      (pageTile B.graph B.model.w P.val).cell.F
      (∑ e, Separation.coeff B.model.T rep.edge A.model.w (.inl P) e *
        (bit (reported x e) - bit (M e))) := by
  have keep := p.retained_tags prot P.property ok feas t same
  have pay := page_trails B.graph B.model.w P.val (ref.load (.inl P)) keep cover each ends
  have eq : (∑ e, Separation.coeff B.model.T rep.edge A.model.w (.inl P) e *
        (bit (reported x e) - bit (M e))) = ∑ e ∈ P.val.val, B.model.w e *
        (bit ((reported x ∘ rep.edge) e) - bit ((M ∘ rep.edge) e)) := by
    rw [Separation.coeff_delta _ _ _ p.coordinates.1,p.coordinates.2.2.1]
    simp only [mul_sub,sum_sub_distrib,Function.comp_apply,Separation.block]
  rw [eq]
  exact pay

end TriangleFree.Forest.Stage.BookPath

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightRoom
public import TriangleFree.FoldPlayable

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b u v r : Fin n} {S T : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d h c : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {K : H.Page} {f g : Fin m → Fin (n+n)} {agree : TipTest n m}
    {Q : H.StepRule ι M (P.removed T)} {q : β}

/-- No capacity, parity or payment check on the dry blue book
requires a hub turn. The two insertions of each incoming transfer
must be separated in every simple selection of trails. -/
theorem playable_blue_of_apart
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (off : M (ι e.val) = false) (on : reported x (ι e.val) = true)
    (dry : P.Dry T (M ∘ ι) e.val)
    {B : BookTrack n m} (trace : J.Traces ι R Z x e B)
    (apart : ∀ A : Finset (Fin m), Set.InjOn B.src A → Set.InjOn B.dst A →
      ∀ h K, P.BlueSend T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) h e.val K →
      let X := blend (M ∘ ι) (reported x ∘ ι) B.index A
      X e.val = true → X (P.chordOf T K) = false) :
    J.Playable ι R Q Z x e := by
  refine ⟨B,trace,?_⟩
  intro A _ _ src dst
  let X := blend (M ∘ ι) (reported x ∘ ι) B.index A
  have mix (i) : X i = (M ∘ ι) i ∨ X i = (reported x ∘ ι) i := by
    unfold X blend
    split <;> simp
  have sub (i) (hi : X i = true) : tint (M ∘ ι) (reported x ∘ ι) i = true := by
    apply Bool.or_eq_true_iff.mpr
    rcases mix i with eq|eq
    · exact .inl (eq.symm.trans hi)
    exact .inr (eq.symm.trans hi)
  have live : tint (M ∘ ι) (reported x ∘ ι) e.val = true := Bool.or_eq_true_iff.mpr (.inr on)
  refine ⟨?_,plan.dry_room l ev e.property (feasible_pull inj same read.feasible).1 off dry sub⟩
  rw [HybridTest,ite_eq_left live]
  refine ⟨mix,fun bad => (bad ⟨off,dry⟩).elim,?_,apart A src dst,fun _ bad =>
    (bad ⟨off,on,dry⟩).elim⟩
  intro _ _ send
  exact (Bool.false_ne_true (off.symm.trans send.2.2.2.2.2.1)).elim

end TriangleFree.Forest.Model.BookGates

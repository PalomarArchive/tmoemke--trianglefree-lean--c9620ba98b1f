-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkChainPolicy
public import TriangleFree.TurnRetainPath

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M : Word m} {A B : Stage n} {r : ℕ}
    {rep : A.model.Replacement B.model} {ι : Fin A.edges → Fin m}
    {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
variable {φ : Policy n M} {W W' : G.TurnRule M}

theorem Marked.assembly (h : Marked φ W A B r rep ι c D Z L) :
    Assembly A B r rep (M ∘ ι) c D Z L := by
  induction h with
  | stop A ι c hx px sep Z read => exact .stop A _ c hx px sep Z read
  | more R l ev C hx px J read fit _ _ _ _ ih =>
    exact .more R l ev C hx px J read fit ih

theorem Marked.extend (h : Marked φ W A B r rep ι c D Z L) (keep : W'.Keeps W) :
    Marked φ W' A B r rep ι c D Z L := by
  induction h with
  | stop A ι c hx px sep Z read => exact .stop A ι c hx px sep Z read
  | more R l ev C hx px J read fit Q good held _ ih =>
    exact .more R l ev C hx px J read fit Q good
      (fun K v e f a => keep K v _ _ (held K v e f a)) ih

/-- All data for the deleted edges can be chosen before the original
key is read. The terminal edges remain unused. -/
theorem removed_turns {X : Word A.edges} (h : Assembly A B r rep X c D Z L)
    (hm : G.Feasible M) (supply : Supply G M φ)
    (ι : Fin A.edges → Fin m) (inj : Function.Injective ι)
    (same : ∀ i, A.graph.edge i = G.edge (ι i)) (orig : X = M ∘ ι) :
    ∃ W : G.TurnRule M, W.Between ι rep.edge ∧ Marked φ W A B r rep ι c D Z L := by
  induction h with
  | stop A X c hx px sep Z read =>
    subst X
    exact ⟨G.noTurns M,fun _ _ _ _ h => False.elim h,.stop A ι c hx px sep Z read⟩
  | @more A B S T a b d own k r H edge page R l ev C rep X c hx px J U read y fit D Z L _ ih =>
    subst X
    obtain ⟨Q,good⟩ := supply A ι inj same (feasible_pull inj same hm) R l ev
    obtain ⟨W,between,marked⟩ :=
      ih (ι ∘ edge) (inj.comp C.inj) (fun i => (C.same i).trans (same _)) rfl
    obtain ⟨W',use,held,keep⟩ := Q.prepend inj same C between
    exact ⟨W',use,.more R l ev C hx px J read fit Q good held (marked.extend keep)⟩

/-- Extend all requested book turns and protect every retained page
on the same original graph, preserving the panel and its initial state. -/
theorem marked {X : Word A.edges} {ψ : Policy n X} (h : Assembly A B r rep X c D Z L)
    (p : BookPath A B r rep) (hm : A.graph.Feasible X) (supply : Supply A.graph X ψ) :
    ∃ R : A.graph.TurnRule X, R.Protects (B.model.T.image rep.page) ∧
      Marked ψ R A B r rep id c D Z L := by
  obtain ⟨W,between,all⟩ :=
    h.removed_turns hm supply id Function.injective_id (fun _ => rfl) rfl
  obtain ⟨R,prot,keep⟩ := p.retained_augment (R := W) hm
    (fun K v i j a => (between K v i j a).2)
  exact ⟨R,prot,all.extend keep⟩

end TriangleFree.Forest.Stage.Assembly

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkSame

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {k : ℕ} {H : Graph n k} {ι : Fin m → Fin k} {B : Word k}
    {r s z : Transcript n k} {U V W : Finset (Fin n)} {c : Fin m}
    {q : ↥(P.treeEdges T)}


theorem transfer_reverse (P : Model G β) (T : Finset (Fin n)) (a b : Fin n)
    (M N : Word m) (agree : TipTest n m) (i j : P.BookIndex T) :
    P.transfer T a b M N agree i j = -P.transfer T a b M N agree j i := by
  rcases i with e|e <;> rcases j with f|f <;> simp only [transfer,freight] <;> ring

/-- Both directions of a compensation transfer are known by either
of its readers. The common transcript may have many other answers. -/
theorem transfer_read (a b : Fin n) (R : H.TurnRule B)
    (same : ∀ i, G.edge i = H.edge (ι i)) (ok : H.Admissible B z)
    {i : P.BookIndex T} (read : H.Completed B (P.bookSites T i) V r z) (j : P.BookIndex T) :
    P.transfer T a b (B ∘ ι) (reported r ∘ ι) (tipAgree ι R r) i j =
      P.transfer T a b (B ∘ ι) (reported z ∘ ι) (tipAgree ι R z) i j := by
  rcases i with e|e <;> rcases j with f|f
  · have red {g h} (pair : e.val = g ∨ e.val = h) :
        P.RedSend T (B ∘ ι) (reported r ∘ ι) (tipAgree ι R r) g h =
          P.RedSend T (B ∘ ι) (reported z ∘ ι) (tipAgree ι R z) g h :=
      funext fun _ => propext (red_read R same ok read pair)
    have blue {g h} (pair : e.val = g ∨ e.val = h) :
        P.BlueSend T (B ∘ ι) (reported r ∘ ι) (tipAgree ι R r) g h =
          P.BlueSend T (B ∘ ι) (reported z ∘ ι) (tipAgree ι R z) g h :=
      funext fun _ => propext (blue_read R same ok read pair)
    simp only [transfer,freight,shipping,red (g := f.val) (.inr rfl),
      red (h := f.val) (.inl rfl),blue (g := f.val) (.inr rfl),blue (h := f.val) (.inl rfl)]
  all_goals rfl

theorem transfer_joint (a b : Fin n) (R : H.TurnRule B)
    (same : ∀ i, G.edge i = H.edge (ι i)) (ok : H.Admissible B z) {i j : P.BookIndex T}
    (left : H.Completed B (P.bookSites T i) V r z)
    (right : H.Completed B (P.bookSites T j) W s z) :
    P.transfer T a b (B ∘ ι) (reported r ∘ ι) (tipAgree ι R r) i j =
      -P.transfer T a b (B ∘ ι) (reported s ∘ ι) (tipAgree ι R s) j i := by
  rw [transfer_read a b R same ok left,transfer_read a b R same ok right]
  exact P.transfer_reverse .. 

end TriangleFree.Forest.Model

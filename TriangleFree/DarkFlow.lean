-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkSender

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

abbrev Shipment (G : Graph n m) := Fin m → Fin m → G.Page → Prop

def BetweenBooks (P : Model G β) (T : Finset (Fin n)) (send : Shipment G) : Prop :=
  ∀ e f K, send e f K → e ∈ P.treeEdges T ∧ f ∈ P.treeEdges T ∧
    ∃ w u v c, Frame K w u v c e f

variable {send : Shipment G} {agree : TipTest n m}

theorem red_between : P.BetweenBooks T (P.RedSend T M N agree) := by
  rintro e f K ⟨_,he,hf,_,_,_,_,w,u,v,c,H,_⟩
  exact ⟨he,hf,w,u,v,c,H⟩

theorem blue_between : P.BetweenBooks T (P.BlueSend T M N agree) := by
  rintro e f K ⟨_,he,hf,_,_,_,_,_,w,u,v,c,H,_⟩
  exact ⟨he,hf,w,u,v,c,H⟩

theorem BetweenBooks.reverse (h : P.BetweenBooks T send) :
    P.BetweenBooks T (fun e f => send f e) := by
  intro e f K sent
  obtain ⟨hf,he,w,u,v,c,H⟩ := h f e K sent
  exact ⟨he,hf,w,v,u,c,H.flip⟩

noncomputable def shipping (P : Model G β) (a b : Fin n) (send : Shipment G)
    (e f : Fin m) : ℚ :=
  ∑ K ∈ P.T.filter (send e f), P.pagePrice a b K

noncomputable def freight (P : Model G β) (T : Finset (Fin n)) (a b : Fin n)
    (send : Shipment G) : P.BookIndex T → P.BookIndex T → ℚ
  | .inl e, .inl f => P.shipping a b send f.val e.val - P.shipping a b send e.val f.val
  | _, _ => 0

theorem BetweenBooks.sum_shipping (l : P.Laws) (h : P.BetweenBooks T send) (e : Fin m) :
    (∑ f ∈ P.treeEdges T, P.shipping a b send e f) =
      ∑ K ∈ P.exports send e, P.pagePrice a b K := by
  simp only [shipping,exports,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro K _
  split
  next ex =>
    obtain ⟨f,sent⟩ := ex
    obtain ⟨he,hf,w,u,v,c,H⟩ := h e f K sent
    rw [sum_eq_single_of_mem f hf,ite_eq_left sent]
    intro g _ ne
    apply ite_eq_right
    intro sent'
    obtain ⟨_,hg,_,_,_,_,J⟩ := h e g K sent'
    exact ne ((J.coedge l he hg).symm.trans (H.coedge l he hf))
  next none =>
    exact sum_eq_zero fun f _ => ite_eq_right (fun k => none ⟨f,k⟩)

theorem BetweenBooks.total (l : P.Laws) (h : P.BetweenBooks T send) (e : ↥(P.treeEdges T)) :
    (∑ i, P.freight T a b send (.inl e) i) =
      (∑ K ∈ P.imports send e.val, P.pagePrice a b K) -
      (∑ K ∈ P.exports send e.val, P.pagePrice a b K) := by
  have pos := h.reverse.sum_shipping (a := a) (b := b) l e.val
  have neg := h.sum_shipping (a := a) (b := b) l e.val
  rw [← sum_attach (P.treeEdges T)] at pos neg
  rw [Fintype.sum_sum_type]
  simp only [freight,sum_sub_distrib,sum_const_zero,add_zero]
  exact congrArg₂ (· - ·) pos neg

theorem freight_hub (i : ↥T) :
    (∑ j, P.freight T a b send (.inr i) j) = 0 := by
  apply sum_eq_zero
  rintro (_|_) _ <;> rfl

end TriangleFree.Forest.Model

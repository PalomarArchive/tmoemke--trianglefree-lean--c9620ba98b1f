-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardData
public import TriangleFree.ShiftDenseBase
public import TriangleFree.ShiftFacesBase

@[expose] public section

/-! Two selected spokes on one side of a book use both incidences at
that hub. Their tips are outside the tree, and neither spoke can
belong to any other book. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

theorem HubPlan.fan_pair (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T)
    (hk : K ∈ P.fan T X e u) (hl : L ∈ P.fan T X e u) (ne : K ≠ L)
    (h : G.Links f u w) (sel : X f = true) :
    w ∉ T ∧ (f ∈ K.val ∨ f ∈ L.val) := by
  obtain ⟨sk,x,ox,_,_,i,H,hi⟩ := mem_fan.mp hk
  obtain ⟨sl,y,oy,_,_,j,J,hj⟩ := mem_fan.mp hl
  have xy : x ≠ y := by
    rintro rfl
    obtain rfl := H.H.unique J.H
    exact ne (R.private_spoke l ev J sl he oy K sk H.turn.mem)
  by_cases xw : x = w
  · subst w
    obtain rfl := h.unique H.H.symm
    exact ⟨ox,.inl H.turn.mem⟩
  by_cases yw : y = w
  · subst w
    obtain rfl := h.unique J.H.symm
    exact ⟨oy,.inr J.turn.mem⟩
  exact (G.slim_paint cap u x y w xy xw yw ((H.H.symm.paint X).trans hi)
    ((J.H.symm.paint X).trans hj) ((h.paint X).trans sel)).elim

theorem HubPlan.fan_card (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T) (_link : G.Links e u v) :
    (P.fan T X e u).card ≤ 2 := by
  by_contra! big
  obtain ⟨K,L,M,hk,hl,hm,kl,km,lm⟩ := two_lt_card_iff.mp big
  obtain ⟨sm,_,out,_,_,_,H,sel⟩ := mem_fan.mp hm
  rcases (R.fan_pair l ev cap he hk hl kl H.H.symm sel).2 with fk|fl
  · exact km (R.private_spoke l ev H sm he out K (mem_fan.mp hk).1 fk)
  · exact lm (R.private_spoke l ev H sm he out L (mem_fan.mp hl).1 fl)

theorem HubPlan.saturated (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T) (_link : G.Links e u v)
    (two : 2 ≤ (P.fan T X e u).card) (h : G.Links f u w) (sel : X f = true) :
    w ∉ T ∧ ∃ K ∈ P.fan T X e u, f ∈ K.val := by
  obtain ⟨K,hk,L,hl,ne⟩ := one_lt_card.mp two
  obtain ⟨out,hit⟩ := R.fan_pair l ev cap he hk hl ne h sel
  refine ⟨out,?_⟩
  rcases hit with fk|fl
  · exact ⟨K,hk,fk⟩
  · exact ⟨L,hl,fl⟩

theorem HubPlan.exclusive (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T) (link : G.Links e u v)
    (two : 2 ≤ (P.fan T X e u).card) (other : g ∈ P.treeEdges T) (ne : e ≠ g) :
    P.fan T X g u = ∅ := by
  apply eq_empty_of_forall_notMem
  intro K hk
  obtain ⟨sk,w,out,_,_,_,H,sel⟩ := mem_fan.mp hk
  obtain ⟨_,L,hl,hit⟩ := R.saturated l ev cap he link two H.H.symm sel
  obtain rfl := R.private_spoke l ev H sk other out L (mem_fan.mp hl).1 hit
  obtain ⟨_,_,_,_,_,_,J,_⟩ := mem_fan.mp hl
  have mem := J.mem
  simp only [H.eq,mem_insert,mem_singleton] at mem
  rcases mem with eq|rfl|rfl
  · exact ne eq
  · exact out (((link_treeEdges H.F (mem_treeEdges.mp he).1).mp he).1)
  · exact out (((link_treeEdges H.H (mem_treeEdges.mp he).1).mp he).1)

end TriangleFree.Forest.Model

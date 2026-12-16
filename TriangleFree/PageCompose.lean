-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageReplace

@[expose] public section

/-! Composition and descent for a sequence of replacements. An arbitrary
number of replacements carries one representation relation. -/
namespace TriangleFree.Forest.Model.Replacement
variable {n m d l : ℕ} {G : Graph n m} {H : Graph n d} {J : Graph n l}
  {β γ δ : Type} [Fintype β] [Fintype γ]
  {P : Model G β} {Q : Model H γ} {R : Model J δ}

def refl (P : Model G β) : Replacement P P where
  edge := id
  page := id
  retained _ h := h
  distinct _ _ _ _ h := h
  edges _ _ := by simp
  represent x _ _ := ⟨x.2, fun _ => rfl, le_refl _⟩
  bound _ h := P.pay_le h

def comp (B : Replacement P Q) (C : Replacement Q R) : Replacement P R where
  edge := B.edge ∘ C.edge
  page := B.page ∘ C.page
  retained L h := B.retained _ (C.retained L h)
  distinct L hl K hk he := C.distinct L hl K hk
    (B.distinct _ (C.retained L hl) _ (C.retained K hk) he)
  edges L hl := by
    simp only [Function.comp_apply,B.edges _ (C.retained L hl),C.edges L hl,Finset.image_image]
  represent x hx safe := by
    obtain ⟨c,hc,pc⟩ := B.represent x hx fun K hk gone =>
      safe K hk fun L hl => gone _ (C.retained L hl)
    have adm : H.Admits (x.1 ∘ B.edge) Q.O c 0 := by
      intro v
      rw [hc]
      exact hx v
    obtain ⟨b,hb,pb⟩ := C.represent (x.1 ∘ B.edge,c) adm (by
      intro K hk gone
      apply B.avoids (x := x) hk
      apply safe _ (B.retained _ hk)
      intro L hl he
      exact gone L hl (B.distinct _ (C.retained _ hl) _ hk he))
    exact ⟨b,fun v => (hb v).trans (hc v),pc.trans pb⟩
  bound y hy := (C.bound y hy).trans_eq B.optimal

def Deletes (B : Replacement P Q) : Prop :=
  ∃ K ∈ P.T, ∀ L ∈ Q.T, B.page L ≠ K

omit [Fintype γ] in
theorem descends {B : Replacement P Q} (h : B.Deletes) : Q.T.card < P.T.card := by
  obtain ⟨K,hk,out⟩ := h
  have sub : Q.T.image B.page ⊂ P.T := by
    constructor
    · intro L hl
      obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hl
      exact B.retained _ hu
    · intro inc
      obtain ⟨U,hu,eq⟩ := Finset.mem_image.mp (inc hk)
      exact out U hu eq
  have eq : (Q.T.image B.page).card = Q.T.card := Finset.card_image_of_injOn
    (fun L hl K hk he => B.distinct L hl K hk he)
  rw [← eq]
  exact Finset.card_lt_card sub

omit [Fintype γ] in
theorem size_mono (B : Replacement P Q) : Q.T.card ≤ P.T.card := by
  have sub : Q.T.image B.page ⊆ P.T := by
    intro L hl
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hl
    exact B.retained _ hu
  have eq : (Q.T.image B.page).card = Q.T.card := Finset.card_image_of_injOn
    (fun L hl K hk he => B.distinct L hl K hk he)
  rw [← eq]
  exact Finset.card_le_card sub

end TriangleFree.Forest.Model.Replacement

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestSlots
public import TriangleFree.PageTriangle

@[expose] public section

/-! Insert a path through two deleted vertices. Its endpoints may already
be adjacent. If both endpoints were deleted too, we can close the square. -/
namespace TriangleFree.Graph
variable {n m : ℕ} {G : Graph n m} {u v a b : Fin n} {e : Fin m} {X : Word m}

def Only (G : Graph n m) (X : Word m) (u a : Fin n) : Prop :=
  ∀ f i, G.Links f u i → X f = true → i = a

theorem Only.absent (h : G.Only X u a) (he : G.Links e u v) (hv : v ≠ a) :
    X e = false := by
  cases hx : X e
  · rfl
  · exact (hv (h _ _ he hx)).elim

theorem Only.place {T : Finset G.Page} (hu : G.Only X u a) (hv : G.Only X v b)
    (hne : a ≠ b) (hx : G.Avoids T X) (he : G.Links e u v) : G.Avoids T (put X e true) :=
  hx.put_safe he fun _ _ _ hf hg xf xg => hne ((hu _ _ hf xf).symm.trans (hv _ _ hg xg))

theorem Only.starts (hx : G.degree X u ≤ 0) (he : G.Links e u v) :
    G.Only (put X e true) u v := by
  intro f i hf hs
  by_cases h : f = e
  · subst f
    exact hf.right_eq he
  · rw [put_of_ne h, hf.absent hx] at hs
    cases hs

theorem Only.skip (h : G.Only X u a) (he : G.Links e v b) (hv : u ≠ v) (hb : u ≠ b) :
    G.Only (put X e true) u a := by
  intro f i hf hs
  by_cases hfe : f = e
  · subst f
    exact ((hf.cases_ends he).elim (fun h => hv h.1) (fun h => hb h.1)).elim
  · rw [put_of_ne hfe] at hs
    exact h _ _ hf hs

theorem Links.degree_away (he : G.Links e v b) (X : Word m) (hv : u ≠ v) (hb : u ≠ b) :
    G.degree (put X e true) u = G.degree X u := by
  simp [degree_put, he.incidence, hv, hb]

end TriangleFree.Graph

namespace TriangleFree.Forest
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type}
    {u v a b : Fin n} {e f g i : Fin m}

theorem del_insert_slot {s : Finset (Fin n)} (h : a ∉ s) :
    del (insert a s) = del s + (slot a + slot a) := by
  funext v
  by_cases hv : v = a
  · subst v
    norm_num [del, slot, h]
  · simp [del, slot, hv]

namespace Model
variable (P : Model G β) {r : Vec n} {x : Word m × β}

theorem place (he : G.Links e u v) (hx : P.Valid (r + (slot u + slot v)) x)
    (hx0 : x.1 e = false) (avoid : G.Avoids P.T (put x.1 e true)) :
    P.Valid r (put x.1 e true, x.2) ∧ P.pay (put x.1 e true, x.2) = P.pay x + P.w e := by
  refine ⟨⟨avoid, fun j => ?_⟩, ?_⟩
  · have := hx.2 j
    simp only [Pi.add_apply] at this
    simp [degree_put, hx0, bit, pair_slots he]
    linarith
  · simp [pay, value_put, hx0, bit]
    ring

theorem path {r : Vec n} (he : G.Links e u v) (hf : G.Links f u a)
    (hg : G.Links g v b) (hva : v ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    (hx : P.Valid (r + del {u,v} + slot a + slot b) x) (hu : G.degree x.1 u ≤ 0)
    (hv : G.degree x.1 v ≤ 0) :
    let y := (put (put (put x.1 f true) g true) e true, x.2)
    P.Valid r y ∧ P.pay y = P.pay x + P.w f + P.w g + P.w e := by
  have eq : r + del {u,v} + slot a + slot b =
      r + (slot u + slot v) + (slot v + slot b) + (slot u + slot a) := by
    rw [del_insert_slot (by simpa using he.ne), del_single]
    ac_rfl
  rw [eq] at hx
  obtain ⟨x₁,p₁⟩ := P.place hf hx (hf.absent hu) (hx.1.put_free hf hu)
  have hv' : G.degree (put x.1 f true) v ≤ 0 := by
    rw [hf.degree_away _ he.ne.symm hva]; exact hv
  obtain ⟨x₂,p₂⟩ := P.place hg x₁ (hg.absent hv') (x₁.1.put_free hg hv')
  have au := (Only.starts hu hf).skip hg he.ne hub
  have bv := Only.starts hv' hg
  obtain ⟨x₃,p₃⟩ := P.place he x₂ (au.absent he hva) (au.place bv hab x₂.1 he)
  exact ⟨x₃, by rw [p₃,p₂,p₁]⟩

theorem square (he : G.Links e u v) (hf : G.Links f u a)
    (hg : G.Links g v b) (hi : G.Links i a b) (hva : v ≠ a) (hub : u ≠ b)
    (hx : P.Valid (del {u,v,a,b}) x) :
    ∃ y, P.Valid 0 y ∧ P.pay y = P.pay x + P.w f + P.w g + P.w e + P.w i := by
  have hu := P.deleted hx (i := u) (by simp [del])
  have hv := P.deleted hx (i := v) (by simp [del])
  have ha := P.deleted hx (i := a) (by simp [del])
  have hb := P.deleted hx (i := b) (by simp [del])
  have eq : del {u,v,a,b} = (0 + (slot a + slot b)) + del {u,v} + slot a + slot b := by
    rw [del_insert_slot (by simp [he.ne,hf.ne,hub]), del_insert_slot (by simp [hva,hg.ne]),
      del_insert_slot (by simpa using hi.ne), del_single,
      del_insert_slot (by simpa using he.ne), del_single, zero_add]
    ac_rfl
  rw [eq] at hx
  obtain ⟨h,p⟩ := P.path he hf hg hva hub hi.ne hx hu hv
  have au := ((Only.starts ha hf.symm).skip hg hva.symm hi.ne).skip he hf.ne.symm hva.symm
  have hb' : G.degree (put x.1 f true) b ≤ 0 := by
    rw [hf.degree_away _ hub.symm hi.ne.symm]; exact hb
  have bv := (Only.starts hb' hg.symm).skip he hub.symm hg.ne.symm
  obtain ⟨h',p'⟩ := P.place hi h (au.absent hi hub.symm) (au.place bv he.ne h.1 hi)
  exact ⟨_,h',by rw [p',p]⟩

end Model
end TriangleFree.Forest

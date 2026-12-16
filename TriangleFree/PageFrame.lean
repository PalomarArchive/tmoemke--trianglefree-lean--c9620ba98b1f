-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageShared
public import TriangleFree.PageReserve
public import TriangleFree.ForestFork

@[expose] public section

/-! A page with three named opposite edges. Virtual double edges and
the real triangle use exactly the same deletion optima as in the graph. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type}
  {i j k : Fin n} {e f g : Fin m} {K : G.Page}
  {P : Model G β} {x y : Word m × β}

/-- e is opposite i, f opposite j and g opposite k. -/
structure Frame (K : G.Page) (i j k : Fin n) (e f g : Fin m) : Prop where
  E : G.Links e j k
  F : G.Links f i k
  H : G.Links g i j
  eq : K.val = {e,f,g}

def Outside (K : G.Page) (x : Word m × β) : Prop :=
  ∀ t ∈ K.val, x.1 t = false

theorem Outside.next (hx : Outside K x) (hy : Outside K y) {a b : Word m × β}
    (keep : ∀ t, x.1 t = false → y.1 t = false → a.1 t = false ∧ b.1 t = false) :
    Outside K a ∧ Outside K b :=
  ⟨fun t ht => (keep t (hx t ht) (hy t ht)).1,fun t ht => (keep t (hx t ht) (hy t ht)).2⟩

namespace Frame
variable (H : Frame K i j k e f g)
include H

theorem swap : Frame K j i k f e g :=
  ⟨H.F,H.E,H.H.symm,by rw [H.eq,Finset.insert_comm]⟩

theorem flip : Frame K i k j e g f :=
  ⟨H.E.symm,H.H,H.F,by rw [H.eq,Finset.pair_comm f g]⟩

theorem turn : Frame K k i j g e f := H.flip.swap

theorem mem : e ∈ K.val := by simp [H.eq]

theorem outside (hx : P.Valid (del {j,k}) x) : Outside K x := by
  have hj := P.deleted hx (i := j) (by simp [del])
  have hk := P.deleted hx (i := k) (by simp [del])
  intro t ht
  simp only [H.eq,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact H.E.absent hj
  · exact H.F.symm.absent hk
  · exact H.H.symm.absent hj

theorem insert (hx : P.Valid (del {i,j,k}) x) (hk : K ∈ P.T) :
    ∃ y, (P.relax K).Valid 0 y ∧ P.pay y = P.pay x + P.w e + P.w f + P.w g := by
  have hi := P.deleted hx (i := i) (by simp [del])
  have hj := P.deleted hx (i := j) (by simp [del])
  have hk' := P.deleted hx (i := k) (by simp [del])
  have hs : del {i,j,k} = (slot j + slot k) + (slot j + slot i) + (slot i + slot k) := by
    rw [del_three H.H.ne H.F.ne H.E.ne]
    ac_rfl
  rw [hs] at hx
  obtain ⟨hv,pv⟩ := P.place H.F hx (H.F.absent hi) (hx.1.put_free H.F hi)
  have hj' : G.degree (put x.1 f true) j ≤ 0 := by
    rw [H.F.degree_away _ H.H.ne.symm H.E.ne]; exact hj
  obtain ⟨hw,pw⟩ := P.place H.H.symm hv (H.H.symm.absent hj') (hv.1.put_free H.H.symm hj')
  have ne₁ := H.E.apart H.H.symm H.F.ne.symm
  have ne₂ := H.E.symm.apart H.F.symm H.H.ne.symm
  have ne₃ := H.F.apart H.H H.E.ne.symm
  have abs : put (put x.1 f true) g true e = false := by
    rw [put_of_ne ne₁,put_of_ne ne₂,H.E.absent hj]
  have sel : ∀ t ∈ K.val, put (put (put x.1 f true) g true) e true t = true := by
    simp [H.eq,put_of_ne ne₂.symm,put_of_ne ne₁.symm,put_of_ne ne₃]
  obtain ⟨_,h⟩ := P.violation H.E hw abs hk sel
  exact ⟨_,h,by rw [P.put_pay abs,pw,pv]; ring⟩

variable [Fintype β]

theorem gain_eq (hk : K ∈ P.T) (hs : P.Indispensable) :
    P.gain K = P.opt (del {i,j,k}) + P.w e + P.w f + P.w g - P.opt 0 := by
  apply le_antisymm
  · obtain ⟨x,hx,p⟩ := P.strip_gain (hs K hk) H.E H.H.symm H.F.symm
      (by rw [H.eq,Finset.pair_comm f g])
    linarith [P.pay_le hx]
  · obtain ⟨x,hx,he⟩ := P.opt_exists _ (del_le {i,j,k})
    obtain ⟨y,hy,hp⟩ := H.insert hx hk
    have le : P.pay y ≤ (P.relax K).opt 0 := (P.relax K).pay_le hy
    unfold gain
    linarith

theorem fork (hx : P.Valid (del {i} + slot j + slot k) x) (off : Outside K x) :
    P.pay x + P.w f + P.w g ≤ P.opt 0 := by
  obtain ⟨y,hy,py⟩ := P.insert_fork H.H.symm H.F H.E.ne hx (fun t ht =>
    (ht.unique H.E).symm ▸ off e H.mem)
  linarith [P.pay_le hy]

theorem single (ex : P.Exchange) (hs : P.Indispensable) (hk : K ∈ P.T)
    (ht : P.gain K ≤ P.q e) (hx : P.Valid (slot j + slot k) x) (off : Outside K x) :
    P.pay x + P.w e ≤ P.opt 0 + P.q e - P.gain K := by
  rcases P.charge H.E hx (off e H.mem) with h | ⟨L,hl,hel,sel,h⟩
  · linarith
  have ne : K ≠ L := by
    rintro rfl
    have he := sel f H.swap.mem
    rw [put_of_ne (H.F.symm.apart H.E.symm H.H.ne),off f H.swap.mem] at he
    cases he
  linarith [P.shared ex hs hk hl ne H.mem hel]

end Frame
end TriangleFree.Forest.Model

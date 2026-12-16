-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchConnected

@[expose] public section

/-! Restore a path or a square while keeping both slots reserved at
one additional vertex. The occupancy choice is unchanged. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β)
    {u v a b d : Fin n} {e f g i : Fin m} {x : Word m × β}

theorem square_reserved (he : G.Links e u v) (hf : G.Links f u a)
    (hg : G.Links g v b) (hi : G.Links i a b) (hva : v ≠ a) (hub : u ≠ b)
    (du : d ≠ u) (dv : d ≠ v) (da : d ≠ a) (db : d ≠ b)
    (hx : P.Valid (del {d,u,v,a,b}) x) :
    ∃ y, P.Valid (del {d}) y ∧ P.pay y = P.pay x + P.w f + P.w g + P.w e + P.w i := by
  have hu := P.deleted hx (i := u) (by simp [del])
  have hv := P.deleted hx (i := v) (by simp [del])
  have ha := P.deleted hx (i := a) (by simp [del])
  have hb := P.deleted hx (i := b) (by simp [del])
  have eq : del {d,u,v,a,b} =
      (del {d} + (slot a + slot b)) + del {u,v} + slot a + slot b := by
    rw [del_insert_slot (by simp [du,dv,da,db]),
      del_insert_slot (by simp [he.ne,hf.ne,hub]), del_insert_slot (by simp [hva,hg.ne]),
      del_two hi.ne, del_single, del_two he.ne]
    ac_rfl
  rw [eq] at hx
  obtain ⟨h,p⟩ := P.path he hf hg hva hub hi.ne hx hu hv
  have au := ((Only.starts ha hf.symm).skip hg hva.symm hi.ne).skip he hf.ne.symm hva.symm
  have hb' : G.degree (put x.1 f true) b ≤ 0 := by
    rw [hf.degree_away _ hub.symm hi.ne.symm]; exact hb
  have bv := (Only.starts hb' hg.symm).skip he hub.symm hg.ne.symm
  obtain ⟨h',p'⟩ := P.place hi h (au.absent hi hub.symm) (au.place bv he.ne h.1 hi)
  exact ⟨_,h',by rw [p',p]⟩

theorem path_reserved [Fintype β] (he : G.Links e u v) (hf : G.Links f u a)
    (hg : G.Links g v b) (hva : v ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    (du : d ≠ u) (dv : d ≠ v)
    (hx : P.Valid (del {d,u,v} + slot a + slot b) x) :
    P.pay x + P.w f + P.w g + P.w e ≤ P.opt (del {d}) := by
  have hu := P.deleted hx (i := u) (by simp [del,slot,hf.ne,hub])
  have hv := P.deleted hx (i := v) (by simp [del,slot,hva,hg.ne])
  rw [del_insert_slot (by simp [du,dv]),← del_single,add_comm (del {u,v})] at hx
  obtain ⟨h,p⟩ := P.path he hf hg hva hub hab hx hu hv
  exact p ▸ P.pay_le h

end TriangleFree.Forest.Model

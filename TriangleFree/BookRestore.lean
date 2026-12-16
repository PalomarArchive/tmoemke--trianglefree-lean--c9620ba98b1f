-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubRestore
public import TriangleFree.BookSlots

@[expose] public section

/-! Restore the two labels of a pair in succession. A tagged label
takes one tip slot and one hub slot. A free label needs no insertion. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d : Fin m} {x : Word m × β}
    {ι : Type} [DecidableEq ι] {A : Finset ι}
    {f h u : ι → Fin n} {tag : ι → Option (Fin m)} {g : ι → ℚ} {s t : ι}
    {pages : Fin m → Finset G.Page}

theorem Restores.one {z : Option (Fin m)} {r : Vec n} (slotInfo : P.Restores T i j z)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid (r + slot j + changeSlot T i) x) (ex : P.Exterior T x)
    (fresh : ∀ e ∈ P.removed T, z = some e → x.1 e = false) :
    ∃ y, P.Valid r y ∧ P.Exterior T y ∧ P.pay y = P.pay x + P.face z ∧
      ∀ e, y.1 e = true → x.1 e = true ∨ z = some e := by
  rcases slotInfo with ⟨rfl,rfl,hin⟩|⟨e,f,g,K,v,rfl,H,hk,he,out⟩
  · simp [changeSlot,hin] at hx
    exact ⟨x,hx,ex,by simp [face],fun _ sel => .inl sel⟩
  · have mg : g ∈ P.removed T := mem_removed.mpr (.inr ⟨K,⟨hk,e,H.mem,he⟩,H.turn.mem⟩)
    rw [changeSlot,ite_eq_right out,add_right_comm] at hx
    obtain ⟨valid,ext,pay⟩ := R.restore_spoke l ev H hk he out r hx ex (fresh g mg rfl)
    refine ⟨_,valid,ext,pay,?_⟩
    intro k sel
    by_cases ne : k = g
    · exact .inr (by rw [ne])
    · exact .inl ((put_of_ne ne x.1 true).symm.trans sel)

theorem BookSlots.restore (D : P.BookSlots T own a b A f h u tag g pages)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hs : s ∈ A) (ht : t ∈ A) (ne : s ≠ t)
    (hx : P.Valid (demand T f {s,t}) x) (miss : Blank (P.removed T) x.1) :
    ∃ y, P.Valid (holes T (u s) (u t)) y ∧ P.Exterior T y ∧
      P.pay y = P.pay x + P.face (tag s) + P.face (tag t) ∧
      ∀ e ∈ P.removed T, y.1 e = true → tag s = some e ∨ tag t = some e := by
  let r := holes T (u s) (u t)
  have eq : demand T f {s,t} =
      r + Forest.slot (u t) + changeSlot T (f t) + Forest.slot (u s) + changeSlot T (f s) := by
    rw [demand_pair T f ne]
    unfold r holes
    abel
  rw [eq] at hx
  obtain ⟨z,hz,ez,pz,sz⟩ := (D.slot s hs).one R l ev hx (blank_exterior miss)
    (fun e he _ => miss e he)
  have fresh : ∀ e ∈ P.removed T, tag t = some e → z.1 e = false := by
    intro e he te
    by_contra bad
    rcases sz e (Bool.eq_true_of_not_eq_false bad) with sel|se
    · exact Bool.false_ne_true ((miss e he).symm.trans sel)
    · exact ne (D.unique s hs t ht e se te)
  obtain ⟨y,hy,ey,py,sy⟩ := (D.slot t ht).one R l ev hz ez fresh
  refine ⟨y,hy,ey,by rw [py,pz],?_⟩
  intro e he sel
  rcases sy e sel with ze|te
  · exact .inl ((sz e ze).resolve_left (fun xe => Bool.false_ne_true ((miss e he).symm.trans xe)))
  exact .inr te

end TriangleFree.Forest.Model

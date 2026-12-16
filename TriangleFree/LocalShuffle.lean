-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalShape

@[expose] public section

/-!
Two disjoint local projections may commute past one another. The
identity includes the names of all sites and the predicates recording
zero outputs along the corresponding local paths.
-/
namespace TriangleFree.Search.Position.GateTrack

variable {m : ℕ} {t : GateTrack m} {s r : ParitySite m}
    {p q : GateKey m} {i : Fin m} {g : Word m → Word m}

theorem slot_push :
    (t.push s p).atSlot i ↔ i = s.i ∨ t.atSlot i ∧ Clear s i := by
  constructor
  · rintro ⟨k,z,⟨eq,_,_⟩ | ⟨j,w,mem,rfl,rfl⟩⟩
    · exact .inl eq
    by_cases h : j = s.i ∨ j = s.j
    · exact .inl (ite_eq_left h)
    rw [up,ite_eq_right h]
    exact .inr ⟨⟨_,_,mem⟩,not_or.mp h⟩
  rintro (eq | ⟨⟨k,z,mem⟩,off⟩)
  · exact ⟨p,_,.inl ⟨eq,rfl,rfl⟩⟩
  exact ⟨k,_,.inr ⟨i,z,mem,(ite_eq_right (not_or.mpr off)).symm,rfl⟩⟩

theorem apart_symm (h : s.Apart r) : r.Apart s :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

theorem key_apart (h : s.Apart r) : key (r.project ∘ g) s = key g s := by
  apply Prod.ext
  · exact funext fun _ => r.outside _ h.1 h.2.1
  funext U
  change s.project (r.project (g U)) s.i = s.project (g U) s.i
  rw [s.commute _ h,r.outside _ h.1 h.2.1]

theorem free_apart (h : s.Apart r) : Free (r.project ∘ g) s ↔ Free g s := by
  simp only [Free,Function.comp_apply,r.outside _ h.1 h.2.1,
    r.outside _ h.2.2.1 h.2.2.2]

theorem apart_of_free (off : Clear r s.i) (free : Free (s.project ∘ g) r) : s.Apart r := by
  obtain ⟨⟨U,hu⟩,⟨V,hv⟩⟩ := free
  refine ⟨off.1,off.2,?_,?_⟩
  · intro e
    simp [← e,s.erased] at hu
  intro e
  simp [← e,s.erased] at hv

private theorem comm_at (h : s.Apart r) (j : Fin m) (w : Word m → Prop) :
    up r (up s j) = up s (up r j) ∧
    extend r q (up s j) (extend s p j w) = extend s p (up r j) (extend r q j w) := by
  obtain ⟨a,b,c,d⟩ := h
  by_cases hs : j = s.i ∨ j = s.j
  · rcases hs with rfl | rfl <;> simp [up,extend,a,b,c,d]
  by_cases hr : j = r.i ∨ j = r.j
  · rcases hr with rfl | rfl <;> simp [up,extend,a.symm,b.symm,c.symm,d.symm]
  simp [up,extend,hs,hr]

private theorem commute_push_imp (h : s.Apart r) {k : GateKey m} {z : Word m → Prop}
    (mem : ((t.push s p).push r q) i k z) : ((t.push r q).push s p) i k z := by
  rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨j,w,prev,rfl,rfl⟩
  · have off : ¬(r.i = s.i ∨ r.i = s.j) := not_or.mpr ⟨h.1.symm,h.2.2.1.symm⟩
    exact .inr ⟨r.i,_,.inl ⟨rfl,rfl,rfl⟩,(ite_eq_right off).symm,(ite_eq_right off).symm⟩
  rcases prev with ⟨rfl,rfl,rfl⟩ | ⟨l,v,base,rfl,rfl⟩
  · have off : ¬(s.i = r.i ∨ s.i = r.j) := not_or.mpr ⟨h.1,h.2.1⟩
    exact .inl ⟨ite_eq_right off,rfl,ite_eq_right off⟩
  obtain ⟨a,b⟩ := comm_at (p := p) (q := q) h l v
  exact .inr ⟨_,_,.inr ⟨_,_,base,rfl,rfl⟩,a,b⟩

theorem commute_push (h : s.Apart r) :
    (t.push s p).push r q = (t.push r q).push s p := by
  funext j k z
  exact propext ⟨commute_push_imp h,commute_push_imp (apart_symm h)⟩

end TriangleFree.Search.Position.GateTrack

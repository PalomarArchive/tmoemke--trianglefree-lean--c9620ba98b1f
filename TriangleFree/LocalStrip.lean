-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalShuffle

@[expose] public section

/-!
Expose any active output as the last local projection. Removing its
fee leaves the same history on the other slots, and restores the
strictly positive fees of any children at that last projection.
-/
namespace TriangleFree.Search.Position
open GateTrack

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ} {f : Word m → Word m}
    {t : GateTrack m} {a : Prices ℝ m}

private noncomputable def maskPrice (s : ParitySite m) (q : Prices ℝ m) : Prices ℝ m :=
  fun i => if i = s.i ∨ i = s.j then 0 else q i

private theorem pay_strip (s : ParitySite m) (q : Prices ℝ m) (U : Word m) :
    pay q (s.project U) = pay (maskPrice s q) U + q s.i * asScalar (s.project U s.i) := by
  have item (j) : q j * asScalar (s.project U j) =
      maskPrice s q j * asScalar (U j) +
      (if j = s.i then q s.i * asScalar (s.project U s.i) else 0) := by
    by_cases h : j = s.i
    · subst j
      simp [maskPrice]
    by_cases e : j = s.j
    · subst j
      simp [maskPrice,s.erased,asScalar,h]
    simp [maskPrice,h,e,s.outside U h e]
  unfold pay
  rw [Finset.sum_congr rfl (fun j _ => item j),Finset.sum_add_distrib]
  simp

private theorem clear_of_apart {s r : ParitySite m} {j}
    (h : r.Apart s) (hj : j = r.i ∨ j = r.j) : Clear s j := by
  rcases hj with rfl | rfl
  · exact ⟨h.1,h.2.1⟩
  exact h.2.2

theorem LocalShape.strip (shape : LocalShape S F f t a) (i : Fin m) (active : t.atSlot i) :
    ∃ (g : Word m → Word m) (u : GateTrack m) (b : Prices ℝ m) (s : ParitySite m),
      s.i = i ∧ f = s.project ∘ g ∧ t = u.push s (GateTrack.key g s) ∧
      LocalShape S (fun U => F U - a i * asScalar (f U i)) g u b ∧ GateTrack.Free g s ∧
      (∀ j, u.atSlot j → GateTrack.Clear s j → b j = a j) ∧
      (∀ j, u.atSlot j → (j = s.i ∨ j = s.j) → 0 < b j) := by
  induction shape generalizing i with
  | start =>
    obtain ⟨_,_,dead⟩ := active
    exact dead.elim
  | @move F f t a G b _ q score cost ih =>
    have rate := cost i active
    obtain ⟨g,u,c,s,rfl,rfl,rfl,base,free,same,pos⟩ := ih i active
    refine ⟨g,u,c + maskPrice s q,s,rfl,rfl,rfl,.move base (maskPrice s q) ?_ ?_,
      free,?_,?_⟩
    · intro U
      rw [score,rate,Function.comp_apply,pay_strip]
      ring
    · exact fun _ _ => rfl
    · intro j hj off
      have slot := (slot_push (p := key g s)).mpr (.inr ⟨hj,off⟩)
      simp only [Pi.add_apply,maskPrice,ite_eq_right (not_or.mpr off),same j hj off,cost j slot]
    intro j hj used
    simp only [Pi.add_apply,maskPrice,ite_eq_left used,add_zero,pos j hj used]
  | @push F f t a r b prev free paid zero keep ih =>
    rcases slot_push.mp active with rfl | ⟨old,off⟩
    · refine ⟨f,t,a,r,rfl,rfl,rfl,?_,free,fun j hj h => (keep j hj h).symm,paid⟩
      simpa only [zero,zero_mul,sub_zero] using prev
    have rate := keep i old off
    obtain ⟨g,u,c,s,rfl,rfl,rfl,base,allow,same,pos⟩ := ih i old
    have sep : s.Apart r := apart_of_free off free
    have rev := apart_symm sep
    let d : Prices ℝ m := fun j => if j = r.i then 0 else c j
    refine ⟨r.project ∘ g,u.push r (key g r),d,s,rfl,?_,?_,?_,(free_apart sep).mpr allow,?_,?_⟩
    · exact funext fun U => r.commute s rev (g U)
    · rw [key_apart rev,key_apart sep,commute_push sep]
    · simp only [Function.comp_apply,r.outside _ off.1 off.2,rate]
      refine .push base ((free_apart rev).mp free) ?_ (by simp [d]) ?_
      · intro j hj used
        have clear := clear_of_apart rev used
        rw [same j hj clear]
        exact paid j (slot_push.mpr (.inr ⟨hj,clear⟩)) used
      exact fun _ _ h => ite_eq_right h.1
    · intro j hj clear
      rcases slot_push.mp hj with rfl | ⟨mem,stay⟩
      · simp [d,zero]
      rw [keep j (slot_push.mpr (.inr ⟨mem,clear⟩)) stay]
      exact (ite_eq_right stay.1).trans (same j mem clear)
    intro j hj used
    have stay := clear_of_apart sep used
    have mem := ((slot_push.mp hj).resolve_left stay.1).1
    simp only [d,ite_eq_right stay.1,pos j mem used]

end TriangleFree.Search.Position

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Funded

@[expose] public section

/-!
Project one original feasible assignment through all the stored gates.
It agrees on the surviving ordinary wires and selects an odd number
of marks at each live center.
-/
namespace TriangleFree.Search.Stored
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {L : Layout (Port n m)} {S D : Domain n m}
    {G K : Table n m ℝ} {H : Family n m} (B : Stored W D K L S G H)

def project (Y : Assignment n m) : Assignment n m :=
  fun v => B.f v (Y v)

variable {Y : Assignment n m}

theorem shadow (feas : Feasible W D Y) :
    accepts S (B.project Y) ∧
    (∀ p : Port n m, B.project Y p.1 p.2 = B.project Y (L.wire p).1 (L.wire p).2) ∧
    ∀ g ∈ L.groups, Odd (g.filter fun p => B.project Y p.1 p.2 = true).card := by
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [B.dom v]
    exact Finset.mem_image_of_mem _ (feas.1 v)
  · intro a
    by_cases fixed : L.wire a = a
    · rw [fixed]
    have other : L.wire (L.wire a) ≠ L.wire a := L.inv.injective.ne fixed
    unfold project
    rw [(B.original a fixed).2,(B.original (L.wire a) other).2,feas.2 a,
      (B.original a fixed).1]
  intro g hg
  have inj : Set.InjOn B.frame.lab ↑g := fun a ha b hb =>
    B.frame.inj a b (L.live_mark hg ha) (L.live_mark hg hb)
  have parity := row_odd (B.rows.2 _ (B.frame.old g hg)) feas.2
  rw [Finset.sum_image inj] at parity
  have one : ((g.filter fun p => B.project Y p.1 p.2 = true).card : ZMod 2) = 1 := by
    rw [← Finset.sum_boole]
    apply Eq.trans _ parity
    refine Finset.sum_congr rfl fun a ha => ?_
    have live := L.live_mark hg ha
    rw [B.frame.gate a live,B.frame.reads a live]
    rfl
  rw [Nat.odd_iff]
  simpa only [ZMod.val_natCast,ZMod.val_one] using congrArg ZMod.val one

theorem hits_all (feas : Feasible W D Y) (g) (hg : g ∈ L.groups) :
    ∃ p ∈ g, B.project Y p.1 p.2 = true := by
  obtain ⟨k,hk⟩ := (B.shadow feas).2.2 g hg
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (lt_of_lt_of_eq (by omega) hk.symm)
  exact ⟨p,Finset.mem_filter.mp hp⟩

end TriangleFree.Search.Stored

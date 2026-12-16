-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Many
public import TriangleFree.Advance

@[expose] public section

/-!
For a simultaneous search from every mark we charge each reached port
once. Distinct searches may reach the same port. A turn between
two reached ports has positive rate even when the ports are reached
from different marks.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual
open scoped Classical

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {G : Table n m ℝ}
    {D : Finset (Port n m)} (B : FirstCycle W S G D)
    (H K : Table n m ℝ) {p q : Port n m}

noncomputable def unionSlope (p : Port n m) : ℝ :=
  if B.reached H p then 1 else if B.reached H (W.rev p) then -1 else 0

theorem union_left (i : Fin B.k) : B.unionSlope H (B.C.left i) = 1 := by
  have hp : B.reached H (B.C.left i) := ⟨i,.start (.inl rfl)⟩
  simp [unionSlope,hp]

theorem union_exclusive (clear : ¬ B.crossing H)
    (ok : B.outside p ∧ aligned W B.current p) (hp : B.reached H p) :
    ¬ B.reached H (W.rev p) := by
  obtain ⟨i,hi⟩ := hp
  intro hm
  cases hi with
  | start hr => exact hr.bad ok
  | @step x y hx edge _ =>
    change B.reached H (W.rev (W.rev y)) at hm
    rw [W.inv] at hm
    exact clear ⟨x,y,⟨i,hx⟩,hm,edge⟩

theorem union_pair (clear : ¬ B.crossing H) (ok : B.outside p ∧ aligned W B.current p) :
    B.unionSlope H (W.rev p) = -B.unionSlope H p := by
  by_cases hp : B.reached H p
  · simp [unionSlope,hp,B.union_exclusive H clear ok hp,W.inv p]
  by_cases hm : B.reached H (W.rev p) <;> simp [unionSlope,hp,hm,W.inv p]

private theorem unreached_bad (off : B.outside p) (bad : ¬ aligned W B.current p) :
    ¬ B.reached H p := by
  rintro ⟨i,hp⟩
  have root := (Network.input_bad (N := B.active H i) (p := p) (fun h => bad h.2)).mp hp
  change p = B.C.left i ∨ p = W.rev (B.C.left i) at root
  rcases root with rfl | rfl
  · exact (off i).1 rfl
  exact (B.outside_mate off i).1 (W.inv _)

theorem union_bad (off : B.outside p) (bad : ¬ aligned W B.current p) :
    B.unionSlope H p = 0 := by
  have hm := mt (aligned_mate W B.current p).mp bad
  simp [unionSlope,B.unreached_bad H off bad,B.unreached_bad H (B.outside_mate off) hm]

theorem union_output (clear : ¬ B.crossing H) (miss : ¬ B.hit H)
    (hp : B.reached H p) (edge : Link B.dom H B.current p q) :
    (B.outside q ∧ aligned W B.current q) ∧ ¬ B.reached H q ∧ B.reached H (W.rev q) := by
  have hn : ¬ B.reached H q := fun h => clear ⟨p,q,hp,h,edge⟩
  obtain ⟨i,hi⟩ := hp
  have ok : (B.active H i).ok q := by
    by_contra hb
    exact miss ⟨i,p,q,hi,edge,hb,fun h => hn ⟨i,.start h⟩⟩
  exact ⟨ok,hn,i,.step hi edge ok⟩

theorem union_turn (clear : ¬ B.crossing H) (miss : ¬ B.hit H)
    (hp : B.reached H p) (edge : Link B.dom H B.current p q) :
    B.unionSlope H p + B.unionSlope H q = 0 := by
  obtain ⟨_,hn,hm⟩ := B.union_output H clear miss hp edge
  simp [unionSlope,hp,hn,hm]

theorem union_nonpos (hn : ¬ B.reached H p) : B.unionSlope H p ≤ 0 := by
  by_cases hm : B.reached H (W.rev p) <;> simp [unionSlope,hn,hm]

theorem union_safe (clear : ¬ B.crossing H) (miss : ¬ B.hit H)
    (edge : Link B.dom H B.current p q) :
    B.unionSlope H p + B.unionSlope H q ≤ 0 := by
  by_cases hp : B.reached H p
  · exact (B.union_turn H clear miss hp edge).le
  by_cases hq : B.reached H q
  · rw [add_comm]
    exact (B.union_turn H clear miss hq edge.symm).le
  exact add_nonpos (B.union_nonpos H hp) (B.union_nonpos H hq)

/-- The only turns needed to keep every search are the turns at reached ports. -/
theorem union_keep
    (persist : ∀ p q, B.reached H p → Link B.dom H B.current p q → Link B.dom K B.current p q)
    (z : Port n m) (hz : B.reached H z) : B.reached K z := by
  obtain ⟨i,hi⟩ := hz
  refine ⟨i,?_⟩
  induction hi with
  | start hr => exact .start hr
  | @step x y hx edge ok ih => exact .step ih (q := y) (persist x y ⟨i,hx⟩ edge) ok

/-- At a positive-rate turn the next clear search has a new input.
Otherwise its union of reached ports, hence every rate, would be unchanged. -/
theorem union_gain (keep : ∀ z, B.reached H z → B.reached K z)
    (clear : ¬ B.crossing K) (miss : ¬ B.hit K)
    (edge : Link B.dom K B.current p q) (gain : 0 < B.unionSlope H p + B.unionSlope H q) :
    ∃ z, B.reached K z ∧ ¬ B.reached H z := by
  by_contra hn
  have eq : B.reached H = B.reached K := by
    funext z
    exact propext ⟨keep z,fun h => by_contra fun n => hn ⟨z,h,n⟩⟩
  have slopes : B.unionSlope H = B.unionSlope K := by
    funext z
    simp only [unionSlope,eq]
  rw [slopes] at gain
  exact gain.not_ge (B.union_safe K clear miss edge)

end TriangleFree.Search.FirstCycle

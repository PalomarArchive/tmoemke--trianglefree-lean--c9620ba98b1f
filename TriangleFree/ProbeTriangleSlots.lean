-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeTriangle

@[expose] public section

/-! Lift a transfer of degree counts to a pair of different labeled
positions. Zero padding is arbitrary. -/
namespace TriangleFree.TriangleGate
open Finset
variable {m : ℕ} (r : Fin m → Fin 3)

def loads (X : Word m) : Counts :=
  fun c => ∑ i, if r i = c then ((X i).toNat : ℤ) else 0

def Accepts (ok : Fin m → Prop) (X : Word m) : Prop :=
  (∀ i, X i = true → ok i) ∧ valid (loads r X)

variable {r} {i j : Fin m} {X Y : Word m} {ok : Fin m → Prop}

theorem excess (c : Fin 3) (le : loads r X c < loads r Y c) :
    ∃ j, r j = c ∧ X j = false ∧ Y j = true := by
  by_contra! no
  apply le.not_ge
  refine sum_le_sum fun j _ => ?_
  by_cases eq : r j = c
  · cases h : X j
    · simp [eq,no j eq h]
    · cases Y j <;> simp [eq]
  · simp [eq]

theorem partner (hi : X i = true) (yi : Y i = false) {b : Fin 3} {d : Bool}
    (margin : enough (loads r X) (loads r Y) (r i) b d) :
    ∃ j, i ≠ j ∧ r j = b ∧ X j = d ∧ Y j = !d := by
  cases d
  · obtain ⟨j,rj,xj,yj⟩ := excess b margin
    exact ⟨j,by rintro rfl; simp [hi] at xj,rj,xj,yj⟩
  · by_contra! no
    apply (show loads r Y b + (if r i = b then 1 else 0) < loads r X b from margin).not_ge
    have eq : (if r i = b then (1:ℤ) else 0) =
        ∑ j : Fin m, if j = i then (if r i = b then (1:ℤ) else 0) else 0 := by simp
    rw [eq,loads,loads,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases same : i = j
    · subst j
      simp [hi,yi]
    by_cases rb : r j = b
    · cases h : X j
      · cases Y j <;> simp [rb,Ne.symm same]
      · have y : Y j = true := Bool.eq_true_of_not_eq_false (no j same rb h)
        simp [rb,Ne.symm same,y]
    · simp [rb,Ne.symm same]

theorem loads_flip (r : Fin m → Fin 3) (X : Word m) (ne : i ≠ j) :
    loads r (flip X i j) = shift (loads r X) (r i) (r j) (X i) (X j) := by
  funext c
  have eq (k : Fin m) : (if r k = c then ((flip X i j k).toNat : ℤ) else 0) =
      (if r k = c then ((X k).toNat : ℤ) else 0) -
        (if k = i then (if r i = c then direction (X i) else 0) else 0) -
        (if k = j then (if r j = c then direction (X j) else 0) else 0) := by
    by_cases a : k = i
    · subst k
      by_cases h : r i = c <;> cases b : X i <;> simp [h,b,flip,direction,ne]
    by_cases a' : k = j
    · subst k
      by_cases h : r j = c <;> cases b : X j <;> simp [h,b,flip,direction,ne.symm]
    simp [flip,a,a']
  simp [loads,shift,eq,sum_sub_distrib]

theorem Accepts.flip_ok (hx : Accepts r ok X) (hy : Accepts r ok Y)
    (di : X i ≠ Y i) (dj : X j ≠ Y j) (ne : i ≠ j)
    (h : valid (shift (loads r X) (r i) (r j) (X i) (X j))) :
    Accepts r ok (flip X i j) := by
  refine ⟨?_,by rw [loads_flip _ _ ne]; exact h⟩
  intro k hk
  by_cases ch : k = i ∨ k = j
  · have nk : X k ≠ Y k := by rcases ch with rfl | rfl <;> assumption
    apply hy.1 k
    simp only [flip, ite_eq_left ch] at hk
    cases g : X k <;> cases j' : Y k <;> simp_all
  · exact hx.1 k (by simpa only [flip,ite_eq_right ch] using hk)

end TriangleFree.TriangleGate

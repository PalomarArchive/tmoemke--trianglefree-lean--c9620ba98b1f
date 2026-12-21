-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Decisions
public import BitMatch.QuerySpec

@[expose] public section

/-! The adaptive face scan realizes the graph proof's recovery map. -/
namespace BitMatch.Caller
open TriangleFree RationalLP
variable {n m d r : ℕ}

theorem mask_cons (i : Fin m) (Z : List ℕ) :
    mask m (i.val :: Z) = insert i (mask m Z) := by
  ext j
  simp [Fin.val_inj]

theorem scan_eq (x : Plan × ℚ) (ask : Finset (Fin m) → Bool)
    (ok : ∀ Z, trial x.1 x.2 Z = true ↔ ask (mask m Z) = true)
    (is : List (Fin m)) (Z : List ℕ) :
    mask m ((is.map Fin.val).foldl (addIf x) Z) = scan ask is (mask m Z) := by
  induction is generalizing Z with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.foldl_cons,ih,scan]
    unfold addIf
    simp only [ok,mask_cons]
    split <;> simp only [mask_cons]

theorem invert_eq (M : Word m) (Z : List ℕ) :
    invert (List.ofFn M) Z = List.ofFn (flipOutside M (mask m Z)) := by
  unfold invert
  rw [List.length_ofFn]
  apply Codec.tabulate
  intro i
  simp [flipOutside]

theorem recover_eq (x : Plan × ℚ) (M : Word m) (ask : Finset (Fin m) → Bool)
    (hlen : x.1.1.length = m)
    (ok : ∀ Z, trial x.1 x.2 Z = true ↔ ask (mask m Z) = true) :
    invert (List.ofFn M) (pick x) = List.ofFn (recover M ask) := by
  have hr : (List.finRange m).map Fin.val = List.range m := by
    exact List.ext_getElem (by simp) (by intro j h h'; simp)
  have he : mask m [] = ∅ := by ext; simp
  rw [invert_eq,pick,hlen,← hr,scan_eq x ask ok,he,recover]

variable (G : Graph n m) (M : Word m) (L : Lift m d r) (w : Vec m)

theorem choose_spec {S : Finset (Word m)} (hK : Exact S M (G.cone M L))
    (ans : Reply m) (h : Correct M (G.cone M L) w ans) :
    choose (canon G M L w) (List.ofFn M) = List.ofFn (advance M ans) := by
  rw [choose, optimum_spec G M L w hK ans h]
  rcases ans with _ | ⟨v,ask⟩
  · simp [advance]
  · by_cases hv : 0 < v
    · simp only [advance, max_eq_right hv.le, hv, decide_true, ite_true]
      exact recover_eq (canon G M L w,v) M ask (List.length_ofFn)
        (fun Z => (trial_spec G M L w v Z).trans (h.2.2 hv _).symm)
    · simp [advance,hv]

end BitMatch.Caller

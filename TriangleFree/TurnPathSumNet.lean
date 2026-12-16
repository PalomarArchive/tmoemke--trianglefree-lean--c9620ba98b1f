-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPathSum
public import TriangleFree.ProbeArcs

@[expose] public section

/-! Net change at an arbitrary set of ports. Exposed ends always give
the net. If the ports of internally joined ends coincide as well, it can
also be computed from the contributions of all edges. -/
namespace TriangleFree.TurnPath
open Finset Trails
open scoped Classical
variable {α β γ : Type*} {S : α → α → Prop}

theorem begin_map (S : α → α → Prop) (w : β → γ) (f : α → β) (k : α) :
    w (beginAt S f k) = beginAt S (w ∘ f) k := by
  unfold beginAt
  split <;> rfl

theorem end_map (S : α → α → Prop) (w : β → γ) (f g : α → β) (k : α) :
    w (endAt S f g k) = endAt S (w ∘ f) (w ∘ g) k := by
  unfold endAt
  split <;> rfl

variable {E : Type} [Fintype E] [DecidableEq E] {R : E → E → Prop} {m : ℕ}

theorem Partial.net_tags (h : Partial R) (f g : E → Fin m)
    (join : ∀ i j, R i j → g i = f j) (J : Finset E) (T : Node m) :
    net (beginAt R f) (endAt R f g) J T = net f g (univ.filter fun i => tag R i ∈ J) T := by
  let w (a : Fin m) := below T {a}
  have eq := h.sum_tags_diff (w ∘ f) (w ∘ g)
    (fun i j step => congrArg w (join i j step)) J
  simp only [← begin_map,← end_map] at eq
  exact eq.symm

theorem Partial.net_ends (h : Partial R) (f g : E → Fin m) (J : Finset E) (T : Node m) :
    net (beginAt R f) (endAt R f g) J T =
      (∑ i with tag R i ∈ J ∧ Finish R i, below T {g i}) -
        ∑ i with tag R i ∈ J ∧ Start R i, below T {f i} := by
  let w (a : Fin m) := below T {a}
  have eq (k : E) := h.ends_sum (w ∘ f) (w ∘ g) k
  simp only [← begin_map,← end_map] at eq
  unfold net
  have split (p : E → Prop) (t : E → Fin m) :
      (∑ i with tag R i ∈ J ∧ p i, below T {t i}) =
        ∑ k ∈ J, ∑ i with tag R i = k ∧ p i, (w ∘ t) i := by
    classical
    have e := sum_by_tag R (fun i => if p i then (w ∘ t) i else 0) J
    simp only [← sum_filter,filter_filter] at e
    exact e
  rw [split (Finish R) g,split (Start R) f,← sum_sub_distrib]
  exact sum_congr rfl fun k _ => (eq k).symm

end TriangleFree.TurnPath

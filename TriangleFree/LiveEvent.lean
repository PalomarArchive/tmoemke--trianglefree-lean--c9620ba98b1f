-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveSegment

@[expose] public section

/-!
A finite cap follows from feasibility on the original instance.
When there is no decreasing fee, the unchanged maximizing words
cannot persist beyond the entire gap to a feasible assignment.
Taking the minimum over gate events and the cap also covers the
case of coincident events.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {d : Port n m → ℝ} {Z : Assignment n m}

theorem live_cap (dir : X.Direction d) (feas : Feasible W D Z) :
    ∃ t, 0 < t ∧ (∀ s, 0 ≤ s → s ≤ t → Funded X.L (X.along d s)) ∧
      (Active X.L X.S X.G (X.along d t) X.A X.c → X.Vanishing d t) := by
  classical
  by_cases down : ∃ p, X.L.marked p ∧ d p < 0
  · let A := Finset.univ.filter fun p => X.L.marked p ∧ d p < 0
    let stop (p : Port n m) := X.p p / (-d p)
    obtain ⟨q,hq⟩ := down
    obtain ⟨p,hp,first⟩ := A.exists_min_image stop
      ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩
    have ⟨mark,neg⟩ := (Finset.mem_filter.mp hp).2
    have initial : 0 < X.p p := (X.now.funds.nonneg p mark).lt_of_ne
      (fun e => neg.not_ge (dir.start p mark e.symm).le)
    refine ⟨stop p,div_pos initial (neg_pos.mpr neg),?_,fun _ => ⟨p,mark,neg,?_⟩⟩
    · intro s hs hst
      refine ⟨X.along_legal dir s,fun a ha => ?_⟩
      by_cases h : d a < 0
      · have early := hst.trans (first a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,h⟩))
        rw [along]
        linarith [(le_div_iff₀ (neg_pos.mpr h)).mp early]
      exact add_nonneg (X.now.funds.nonneg a ha) (mul_nonneg hs (le_of_not_gt h))
    have endp : stop p * (-d p) = X.p p := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    rw [along]
    linarith
  let cap := X.value - eval Z K + 1
  have pos : 0 < cap := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (X.feasible_lower feas)) one_pos
  refine ⟨cap,pos,?_,?_⟩
  · intro s hs _
    exact ⟨X.along_legal dir s,fun a ha => add_nonneg (X.now.funds.nonneg a ha)
      (mul_nonneg hs (le_of_not_gt fun h => down ⟨a,ha,h⟩))⟩
  intro act
  have lower := (X.refresh act).feasible_lower feas
  rw [X.along_descent dir act] at lower
  unfold cap at lower
  exfalso
  linarith

theorem first_live_event (dir : X.Direction d) (feas : Feasible W D Z) :
    ∃ t, X.LiveSegment d t := by
  obtain ⟨cap,hcap,funds,last⟩ := X.live_cap dir feas
  choose stop pos _ keep _ event using
    fun v => first_price_event (X.exchange v) (X.now.peak v) (dir.safe v) hcap
  let A := insert cap (Finset.univ.image stop)
  have hc : cap ∈ A := Finset.mem_insert_self _ _
  let t := A.min' ⟨cap,hc⟩
  have ht : t ∈ A := A.min'_mem _
  have small : t ≤ cap := A.min'_le _ hc
  have early (v) : t ≤ stop v :=
    A.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem stop (Finset.mem_univ _)))
  have act (s) (hs : 0 ≤ s) (hst : s ≤ t) : Active X.L X.S X.G (X.along d s) X.A X.c := by
    refine ⟨funds s hs (hst.trans small),fun v => ?_,X.now.single⟩
    rw [X.along_current]
    exact keep v s hs (hst.trans (early v))
  have cases : t = cap ∨ ∃ v, stop v = t := by simpa [A] using ht
  have positive : 0 < t := by
    rcases cases with eq | ⟨v,eq⟩
    · rwa [eq]
    rw [← eq]
    exact pos v
  refine ⟨t,dir,positive,act,?_⟩
  by_cases eq : t = cap
  · left
    rw [eq]
    exact last (act cap hcap.le eq.ge)
  obtain ⟨v,ev⟩ := cases.resolve_left eq
  obtain ⟨i,j,turn,old,hrate⟩ := (event v).resolve_left (fun e => eq (ev.symm.trans e))
  refine .inr ⟨v,i,j,?_,old,hrate⟩
  rw [X.along_current,← ev]
  exact turn

end TriangleFree.Search.Position

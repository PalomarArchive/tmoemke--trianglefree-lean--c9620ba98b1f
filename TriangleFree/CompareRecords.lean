-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeObservations

@[expose] public section

/-! A pair of reported answers needs only the union of the two paths.
Removing unused queries cannot decrease transcript mass. -/
namespace TriangleFree.Query
open Finset
variable {V A X Y : Type} [DecidableEq V] [DecidableEq A] {k d e : ℕ}

theorem Law.mass_anti [Fintype A] (L : Law V A k) {s z : Finset (V × A)}
    (sub : s ⊆ z) (budget : z.card ≤ k) : L.mass z ≤ L.mass s := by
  induction z using Finset.strongInductionOn with
  | _ z ih =>
    by_cases h : z ⊆ s
    · rw [Subset.antisymm sub h]
    obtain ⟨⟨v,a⟩,hz,hs⟩ := exists_of_ssubset (show s ⊂ z from ⟨sub,h⟩)
    have lt := lt_of_lt_of_le (card_lt_card (erase_ssubset hz)) budget
    refine le_trans ?_ (ih _ (erase_ssubset hz) (subset_erase.mpr ⟨sub,hs⟩) lt.le)
    rw [← L.step _ lt v]
    have le := single_le_sum (f := fun b => L.mass (insert (v,b) (z.erase (v,a))))
      (fun b _ => L.nonneg _ ((card_insert_le _ _).trans lt)) (mem_univ a)
    rwa [insert_erase hz] at le

namespace Probe
variable {t : Probe V A X} {u : Probe V A Y} {x : X} {y : Y} {z : Record V A}

theorem Reports.small (hx : t.Reports x z) (ht : t.Within d) :
    ∃ s ⊆ z, s.card ≤ d ∧ t.Reports x s := by
  induction t generalizing d with
  | done _ => exact ⟨∅,empty_subset _,by simp,hx⟩
  | ask v next ih =>
    cases d with
    | zero => exact False.elim ht
    | succ d =>
      obtain ⟨a,ha,hr⟩ := hx
      obtain ⟨s,sub,b,r⟩ := ih a hr (ht a)
      exact ⟨insert (v,a) s,insert_subset_iff.mpr ⟨ha,sub⟩,
        (card_insert_le _ _).trans (Nat.succ_le_succ b),
        a,mem_insert_self _ _,r.mono (subset_insert _ _)⟩

theorem Reports.small_pair [Fintype A] {L : Law V A k}
    (hx : t.Reports x z) (hy : u.Reports y z) (ht : t.Within d) (hu : u.Within e)
    (budget : z.card ≤ k) (pos : 0 < L.mass z) :
    ∃ s ⊆ z, s.card ≤ d + e ∧ 0 < L.mass s ∧ t.Reports x s ∧ u.Reports y s := by
  obtain ⟨r,sr,br,hr⟩ := hx.small ht
  obtain ⟨s,ss,bs,hs⟩ := hy.small hu
  have sub : r ∪ s ⊆ z := union_subset sr ss
  exact ⟨r ∪ s,sub,(card_union_le _ _).trans (Nat.add_le_add br bs),
    pos.trans_le (L.mass_anti sub budget),hr.mono subset_union_left,hs.mono subset_union_right⟩

end Probe
end TriangleFree.Query

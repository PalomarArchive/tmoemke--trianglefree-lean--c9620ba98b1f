-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookReplacement

@[expose] public section

/-! A book with no complete leaf and at most one spoke per side
can retain every original spoke. Its parity bit supplies an additional
half budget whenever the number of routed edges is odd. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m} {r : ℚ}

theorem HubPlan.budget_pos (R : P.HubPlan S T a b d own) (l : P.Laws) (he : e ∈ P.treeEdges T) :
    0 < P.budget a b e := by
  apply add_pos_of_pos_of_nonneg (mem_treeEdges.mp he).1.1
  split
  · exact P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
  exact le_rfl

theorem retain_spokes (P : Model G β)
    (hu : (P.fan T X e (G.edge e).1).card ≤ 1) (hv : (P.fan T X e (G.edge e).2).card ≤ 1)
    (none : P.fan T X e (G.edge e).1 ∩ P.fan T X e (G.edge e).2 = ∅)
    (upper : ∀ p U V, P.BookFits T X e p U V →
      P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
      P.bookValue T own a b e p U V - P.oldSpokes T own X e ≤ r) :
    ∃ p : Bool, p.toNat = ((X e).toNat + (P.routed T X e).card) % 2 ∧
      P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e) + bit p) ≤ r := by
  let i := (G.edge e).1
  let j := (G.edge e).2
  let U := P.fan T X e i
  let V := P.fan T X e j
  change U.card ≤ 1 at hu
  change V.card ≤ 1 at hv
  change U ∩ V = ∅ at none
  let m := (X e).toNat + (P.routed T X e).card
  let p := decide (m % 2 = 1)
  have parity : p.toNat = ((X e).toNat + (P.routed T X e).card) % 2 := by
    change p.toNat = m % 2
    by_cases h : m % 2 = 1
    · simp [p,h]
    have zero : m % 2 = 0 := by omega
    simp [p,zero]
  have fit : P.BookFits T X e p U V := by
    change ValidBook (X e) (P.routed T X e).card U V p U V
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · omega
    · omega
    · rw [Nat.even_iff]
      omega
    · rw [Nat.even_iff]
      omega
  have lower := ordinary_pay U V (P.quoteAt T own e i) (P.quoteAt T own e j)
    (P.extraAt T own a b e i j) (P.extraAt T own a b e j i)
    (fun K _ => ⟨P.extraAt_nonneg _ _ _ _ _ _ _ _,P.extraAt_nonneg _ _ _ _ _ _ _ _⟩)
  have bound := upper p U V fit
  rw [bookValue,bookPay,none,sum_empty,sub_zero,oldSpokes] at bound
  refine ⟨p,parity,?_⟩
  linarith only [lower,bound]

theorem HubPlan.present_card (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X)
    (he : e ∈ P.treeEdges T) (on : X e = true)
    (upper : ∀ p U V, P.BookFits T X e p U V →
      P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
      P.bookValue T own a b e p U V - P.oldSpokes T own X e ≤ 0) :
    (P.routed T X e).card ≤ 1 := by
  have hu := R.fan_cap l ev cap he (G.links_edge e)
  have hv := R.fan_cap l ev cap he (G.links_edge e).symm
  rw [on,Bool.toNat_true] at hu hv
  obtain ⟨p,_,le⟩ := P.retain_spokes (by omega) (by omega)
    (avoid.no_full (G.links_edge e) he on) upper
  by_contra! big
  have gt : (1 : ℚ) < ((P.routed T X e).card : ℚ) := by exact_mod_cast big
  have plus : 0 < ((P.routed T X e).card : ℚ) - bit (X e) + bit p := by
    cases p <;> simp only [on,bit,Bool.false_eq_true,↓reduceIte] <;> linarith only [gt]
  exact (mul_pos (half_pos (R.budget_pos l he)) plus).not_ge le

theorem absent_budget (P : Model G β) (off : X e = false) (one : (P.routed T X e).card = 1)
    (hu : P.fan T X e (G.edge e).1 = ∅) (hv : P.fan T X e (G.edge e).2 = ∅)
    (upper : ∀ p U V, P.BookFits T X e p U V →
      P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
      P.bookValue T own a b e p U V - P.oldSpokes T own X e ≤ r) :
    P.budget a b e ≤ r := by
  obtain ⟨p,parity,le⟩ := P.retain_spokes (by simp [hu]) (by simp [hv]) (by simp [hu]) upper
  have hp : p = true := by cases p <;> simp [off,one] at parity ⊢
  simp only [hp,one,off,bit,Nat.cast_one,Bool.false_eq_true,↓reduceIte] at le
  linarith only [le]

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkPrice
public import TriangleFree.WireTreeTransfer

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {U V A : Finset G.Page} {s : G.Page → Fin m}

/-- The pages billed at a sender. A common chord keeps its original
claim even if its final destination changes. -/
noncomputable def billed (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (t : G.Page → Fin m) (e : Fin m) :=
  P.routed T M e ∪ P.charged T N t e

theorem billed_on (l : P.Laws) (pay : P.Partners T N t)
    (h : K ∈ P.billed T M N t e) (on : X (P.chordOf T K) = true) :
    K ∈ P.routed T X e := by
  obtain ⟨sel,mem⟩ : K ∈ P.chords T (fun _ => true) ∧ e ∈ K.val := by
    rcases mem_union.mp h with old|new
    · obtain ⟨k,ek⟩ := mem_routed.mp old
      exact ⟨((P.chords_mask l T M K).mp k).1,ek⟩
    obtain ⟨k,rfl⟩ := mem_charged.mp new
    exact ⟨((P.chords_mask l T N K).mp k).1,(pay K k).2⟩
  exact mem_routed.mpr ⟨(P.chords_mask l T X K).mpr ⟨sel,on⟩,mem⟩

theorem billed_old (P : Model G β) (a b : Fin n) (l : P.Laws) (pay : P.Partners T N t) :
    P.pivotTax a b (P.billed T M N t e) (P.chordOf T) M =
      ∑ K ∈ P.routed T M e, P.pagePrice a b K := by
  rw [← P.pivotTax_all a b (s := P.chordOf T)
    (fun K h => (P.chordOf_spec l (mem_routed.mp h).1).2)]
  symm
  apply sum_subset subset_union_left
  intro K h out
  cases on : M (P.chordOf T K)
  · simp [bit]
  exact (out (billed_on l pay h on)).elim

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

theorem HubPlan.billed_new (pay : P.Partners T N t) :
    (∑ K ∈ P.charged T N t e, P.pagePrice a b K) ≤
      P.pivotTax a b (P.billed T M N t e) (P.chordOf T) N := by
  rw [← P.pivotTax_all a b (s := P.chordOf T)
    (fun K h => (P.chordOf_spec l (mem_charged.mp h).1).2)]
  apply sum_le_sum_of_subset_of_nonneg subset_union_right
  intro K h _
  cases on : N (P.chordOf T K)
  · simp [bit]
  obtain ⟨hk,ek⟩ := routed_at (billed_on l pay h on)
  simpa [bit] using (R.prices l ev he hk ek).2.1.le

theorem HubPlan.billed_safe (pay : P.Partners T N t) (off : X e = false) (room : P.Room T e X)
    (safe : ¬ P.Overloaded T e X) :
    P.pivotTax a b (P.billed T M N t e) (P.chordOf T) X ≤ P.credit T a b e X := by
  have sub : (P.billed T M N t e).filter (fun K => X (P.chordOf T K) = true) ⊆
      P.routed T X e := by
    intro K h
    obtain ⟨hk,on⟩ := mem_filter.mp h
    exact billed_on l pay hk on
  refine le_trans ?_ (R.credit_routed l ev he off room safe)
  have bd := sum_le_sum_of_subset_of_nonneg (f := P.pagePrice a b) sub (by
    intro K h _
    obtain ⟨hk,ek⟩ := routed_at h
    exact (R.prices l ev he hk ek).2.1.le)
  rw [sum_filter] at bd
  simpa only [pivotTax,bit,mul_ite,mul_one,mul_zero] using bd

end TriangleFree.Forest.Model

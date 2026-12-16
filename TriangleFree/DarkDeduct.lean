-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkAccount

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

/-- The designated red edge disappears while the charged blue edge appears.
These sets are chosen before the hybrid is tested. -/
def Outgoing (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (t : G.Page → Fin m) (e : Fin m) (U V : Finset G.Page) (s : G.Page → Fin m) : Prop :=
  (∀ K ∈ U, K ∈ P.routed T M e ∧ M (s K) = true ∧ N (s K) = false) ∧
  (∀ K ∈ V, K ∈ P.charged T N t e ∧ M (P.chordOf T K) = false)

variable {U V : Finset G.Page} {s : G.Page → Fin m}

theorem Outgoing.red (out : P.Outgoing T M N t e U V s) : U ⊆ P.billed T M N t e :=
  fun K h => mem_union_left _ (out.1 K h).1

theorem Outgoing.blue (out : P.Outgoing T M N t e U V s) : V ⊆ P.billed T M N t e :=
  fun K h => mem_union_right _ (out.2 K h).1

theorem billed_at (pay : P.Partners T N t) (h : K ∈ P.billed T M N t e) :
    K ∈ P.T ∧ e ∈ K.val := by
  rcases mem_union.mp h with old|new
  · exact routed_at old
  obtain ⟨ch,rfl⟩ := mem_charged.mp new
  exact ⟨(mem_chords.mp ch).1,(pay K ch).2⟩

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

theorem HubPlan.billed_deduct (pay : P.Partners T N t)
    (out : P.Outgoing T M N t e U V s) (off : X e = false) (room : P.Room T e X)
    (loss : P.Overloaded T e X → ∀ K ∈ P.billed T M N t e, X (P.chordOf T K) = true →
      (K ∈ U ∧ X (s K) = false) ∨ K ∈ V) :
    -(∑ K ∈ U, P.pagePrice a b K) + (P.pivotTax a b (P.billed T M N t e) (P.chordOf T) X +
      P.pivotTax a b U s X - P.pivotTax a b V (P.chordOf T) X) ≤ P.credit T a b e X := by
  by_cases over : P.Overloaded T e X
  · refine le_trans ?_ (R.credit_nonneg l ev he (fun h => by simp [h] at off))
    have cover := loss over
    let C := P.billed T M N t e
    have hu : U = C.filter (fun K => K ∈ U) := filter_mem_eq_inter.trans
      (inter_eq_right.mpr out.red) |>.symm
    have hv : V = C.filter (fun K => K ∈ V) := (filter_mem_eq_inter.trans
      (inter_eq_right.mpr out.blue)).symm
    unfold pivotTax
    rw [hu,hv,sum_filter,sum_filter,sum_filter,← sum_neg_distrib,← sum_add_distrib,
      ← sum_sub_distrib,← sum_add_distrib]
    apply sum_nonpos
    intro K h
    obtain ⟨hk,ek⟩ := billed_at pay h
    have pos := (R.prices l ev he hk ek).2.1.le
    cases ch : X (P.chordOf T K)
    · by_cases red : K ∈ U <;> cases X (s K) <;> simp [bit,red,pos]
    rcases cover _ h ch with ⟨red,no⟩|blue
    · by_cases hb : K ∈ V <;> simp [bit,red,no,hb,pos]
    by_cases red : K ∈ U <;> cases X (s K) <;> simp [bit,red,blue,pos]
  have r : P.pivotTax a b U s X ≤ ∑ K ∈ U, P.pagePrice a b K := by
    refine sum_le_sum fun K h => ?_
    obtain ⟨hk,ek⟩ := billed_at pay (out.red h)
    have pos := (R.prices l ev he hk ek).2.1.le
    cases X (s K) <;> simp [bit,pos]
  have b' : 0 ≤ P.pivotTax a b V (P.chordOf T) X := by
    refine sum_nonneg fun K h => ?_
    obtain ⟨hk,ek⟩ := billed_at pay (out.blue h)
    have pos := (R.prices l ev he hk ek).2.1.le
    cases X (P.chordOf T K) <;> simp [bit,pos]
  have safe := R.billed_safe (M := M) l ev he pay off room over
  linarith only [safe,r,b']

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointFlow
public import TriangleFree.JointLinks
public import TriangleFree.WireCloseLocalEmbed

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

namespace BookGates
open Stage.Assembly.Copy
variable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (move : J.panel.I → J.panel.I → Transcript n k → ℚ)

theorem mask_live (i : ↥T) (p : Fin (m+2))
    (live : Books.Live J.panel (J.grid.hub i p)) : J.grid.allowed p := by
  apply J.grid.hub_mask_of_live (i := i) (C := J.grid.cell (.inr i)) rfl
  intro e he h
  change p = Fin.castAdd 2 e at h
  subst p
  apply live
  · change J.grid.loc (.inr i) (Fin.castAdd 2 e) = none
    simp [BookPanel.loc]
  exact (J.grid.mate_in i e).trans (dite_eq_right he)

theorem reader_price (i : ↥T) (p : Fin (m+2)) (h : J.grid.prices i.val p ≠ 0) :
    J.hubRead i p = .inr i := by
  revert h
  refine Fin.addCases ?_ ?_ p
  · intro j h
    exact (h (Fin.append_left ..)).elim
  exact fun j _ => J.hubRead_right i j

variable {J ι Z}
namespace Reads
variable (read : J.Reads (M ∘ ι) Z)
variable (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (same : ∀ t, H.edge t = G.edge (ι t))

variable (hm : G.Feasible M) (noMove : ∀ i : ↥T, ∀ j, move (.inr i) j = 0)
include read same hm noMove

theorem route_paid (i : ↥T) (c : G.Completed M (P.bookSites T (.inr i)) ∅ x z)
    (ok : G.Admissible M z) :
    (J.routing ι R Z move).fee M (J.layout D l ev) ι (.inr i) x =
      ∑ j : Fin (m+2), J.grid.prices i.val j * sign (Z (.inr i)) j * |J.hubSignal ι R Z x i j| := by
  have hv : i.val ∈ G.centers M (reported x) (P.bookSites T (.inr i)) ∅ :=
    mem_union_left _ (mem_union_left _ (mem_singleton_self _))
  have inj : Function.Injective ι := fun e f h => H.simple (by rw [same,same,h])
  obtain ⟨u,size,count⟩ := read.hubSlot_change (v := i) R inj same hm c ok hv
  change (∑ e, P.removedCoeff T own a b (.inr i) e *
    (bit ((reported x ∘ ι) e) - bit ((M ∘ ι) e))) + ∑ j, move (.inr i) j x = _
  rw [P.removedCoeff_delta T own a b l (.inr i) (M ∘ ι) (reported x ∘ ι),
    sum_eq_zero (fun j _ => congrFun (noMove i j) x),add_zero]
  have changeAt (j : Fin 2) :
      sign (Z (.inr i)) (Fin.natAdd m j) * |J.hubSlot ι R Z x i j| =
        bit (u j) - bit (J.hubBits Z i j) :=
    Panel.Charts.change_abs (J.hubBits Z i) j (u j) (size j)
  rw [Fin.sum_univ_add]
  simp only [BookPanel.prices,Fin.append_left,Fin.append_right,zero_mul,sum_const_zero,zero_add,
    hub_right,abs_neg,mul_assoc,changeAt,← mul_sum,sum_sub_distrib,count,read.hubBits_sum,mul_sub]
  rfl

theorem route_hub (i : ↥T) :
    (J.routing ι R Z move).Gate G M (J.layout D l ev) ι Z (.inr i) := by
  refine .affine (J.grid.prices i.val) 0 ?_ ?_ ?_ ?_
    (read.route_current R move D l ev same hm i)
  · intro p q ne hp hq
    exact even_flip _ (read.valid.1 (.inr i)) ne (J.mask_live i p hp) (J.mask_live i q hq)
  · intro Y _
    rw [zero_add]
    rfl
  · exact J.reader_price i
  exact fun _ _ c ok => (read.route_paid R move D l ev same hm noMove i c ok).le

end Reads
end BookGates

end TriangleFree.Forest.Model

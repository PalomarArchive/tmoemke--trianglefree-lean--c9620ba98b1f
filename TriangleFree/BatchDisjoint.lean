-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchHidden
public import TriangleFree.DecodeDormant
public import TriangleFree.DecodeTrack

@[expose] public section

/-!
A row whose charge vanishes survives every later insertion. Each
first slot of a real visit is therefore at an untouched center,
and its second slot is identically zero. Neither slot can occur in
any later real visit, including at the same gate.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y U V Z : Position W D K} {π ρ : Fin n → Finset (GateKey m)}
    {T : X.L.Round k} {S : U.L.Round l} {r s : Port n m}
    {q : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}

namespace Step
variable (step : X.Step T Y r) (middle : Y.GateStack π U) (next : U.Step S V s)
    (tail : V.GateStack ρ Z) (funds : Z.FundedRows) (act : Active Z.L Z.S Z.G q A c)
    (zero : (Z.refresh act).payment.fee (T.newRow X.B X.A X.c) = 0)

include step middle next tail funds act zero

theorem vanishing_untouched : T.fresh ∈ S.untouched := by
  have post : Y.GateStack (fun _ => Finset.univ) V :=
    .push (middle.mono (fun _ => Finset.subset_univ _)) next (fun _ _ _ => Finset.mem_univ _)
  have full := post.append (tail.mono (fun _ => Finset.subset_univ _))
  have start : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by
    rw [step.labels]; rfl
  obtain ⟨live,label⟩ := full.keep_vanishing funds step.fresh_group act (by rw [start]; exact zero)
  obtain ⟨visible,same⟩ := tail.keep_label live (by rw [← label]; exact post.keep_row step.fresh_group)
  exact next.untouched_of_old visible (by rw [same,← label]; exact middle.keep_row step.fresh_group)

theorem vanishing_apart (v : Fin n)
    (a) (ha : a ∈ T.sites X.A v) (b) (hb : b ∈ S.sites U.A v) :
    a.Apart b := by
  obtain ⟨_,hl,_⟩ := T.mem_sites X.A ha
  have stay := step.vanishing_untouched middle next tail funds act zero
  have left := S.untouched_away stay (T.fresh_of_left hl)
  have right := next.away_dormant (middle.dormant (step.dormant ha))
  obtain ⟨j,l,r,_⟩ := S.mem_sites U.A hb
  have away (i : Fin m) (h : S.away (v,i)) : i ≠ b.i ∧ i ≠ b.j := by
    obtain ⟨u,w⟩ := h j
    rw [l] at u
    rw [r] at w
    exact ⟨fun e => u (by rw [e]),fun e => w (by rw [e])⟩
  exact ⟨(away _ left).1,(away _ left).2,away _ right⟩

end Step
end TriangleFree.Search.Position

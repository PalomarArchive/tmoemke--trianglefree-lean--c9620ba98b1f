-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertTrace
public import TriangleFree.HeightStack
public import TriangleFree.LocalReplay
public import TriangleFree.ReorderChange

@[expose] public section

/-!
Pass from an actual contraction to its static certificate. Conversely,
given the signed corrections and the frozen prices, choose a stored
successor without asking for an active reference at the cut.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}

theorem Position.Step.cut {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
    (h : X.Step T Y r) : X.cut.Step T Y.cut r := by
  refine ⟨h.pos,⟨h.allowed.gate,h.allowed.last,h.allowed.across,h.certified_frozen⟩,
    h.layout,h.sites,h.labels,h.domain,(fun v U _ => congrFun (congrFun h.stored v) U),h.prices,h.row,h.new,h.fees,h.raw,
    h.smaller,h.root,?_⟩
  intro v s hs
  obtain ⟨B,C,e,_⟩ := h.gate_test hs
  exact ⟨B,C,e⟩

namespace Cut

theorem contract (X : Cut W D K) (T : X.L.Round k) {q : Port n m → ℝ}
    (pos : 0 < k) (allow : X.Allowed T q) (prices : T.Retains pos X.p q)
    (test : ∀ v, ∀ s ∈ T.sites X.A v, ∃ B C, X.B.f v C = flip (X.B.f v B) s.i s.j)
    (r : Port n m) (hr : r ∈ T.fresh) :
    ∃ Y, X.Step T Y r ∧ Y.p = q := by
  obtain ⟨B,sites,labels,raw,keep⟩ :=
    X.B.contract_certified T pos allow.gate allow.across allow.last allow.certified prices
  let Y : Cut W D K := ⟨_,_,_,_,B,q,T.project X.A X.A,X.c,⟨prices.next⟩⟩
  exact ⟨Y,⟨pos,allow,rfl,sites,labels,rfl,(fun _ _ _ => rfl),prices,rfl,
    T.fresh_new X.B.frame X.bits pos allow.gate allow.across allow.last,
    (keep X.payment Y.payment).1,raw,T.count_lt pos,hr,test⟩,rfl⟩

variable {X Y : Cut W D K} {T : X.L.Round k} {r : Port n m}

theorem Step.same_score (step : X.Step T Y r) : Y.paid = X.paid := by
  funext v U
  rw [paid,paid,Y.payment.full,X.payment.full,step.raw,step.sites]
  change _ + priceScore Y.p v (T.proj X.A v (X.B.f v U)) = _
  rw [T.price_outside X.A Y.p step.prices.hidden]
  simp only [priceScore,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  abel

theorem Step.frozen_off (step : X.Step T Y r) {g : Finset (Port n m)} (old : g ∈ T.untouched)
    {p : Port n m} (hp : p ∈ g) : (X.p - Y.p) p = 0 := by
  rw [Pi.sub_apply,step.prices.keep p (T.untouched_away old hp)
    (fun h => Finset.disjoint_left.mp (T.fresh_apart old) h hp),sub_self]

theorem Step.freeRegular (step : X.Step T Y r)
    (reg : X.L.FreeRegular X.S X.G X.L.groups) :
    Y.L.FreeRegular Y.S Y.G Y.L.groups := by
  have old : X.L.FreeRegular X.S X.G T.untouched :=
    reg.mono (fun _ hg _ => hg)
  have frozen : X.L.FreeRegular X.S (shift X.G (X.p - Y.p)) T.untouched :=
    old.shift step.prices.old.legal (fun _ _ hg _ hp => step.frozen_off hg hp)
  refine Layout.FreeRegular.congr (G := T.frozenScore X.A X.S X.G X.p Y.p) ?_ (fun v U h => (step.stored v U h).symm)
  rw [step.layout,step.domain]
  exact (T.freeRegular_next step.pos step.allowed.gate step.allowed.last
    step.allowed.certified frozen).mono (fun _ hg _ => Finset.mem_insert.mpr ((T.mem_next step.pos).mp hg))

theorem Stack.freeRegular (path : X.Stack Y k)
    (reg : X.L.FreeRegular X.S X.G X.L.groups) :
    Y.L.FreeRegular Y.S Y.G Y.L.groups := by
  induction path with
  | start => exact reg
  | move _ _ ih => exact ih
  | push _ step ih => exact step.freeRegular ih

theorem Bare.freeRegular (bare : X.Bare) : X.L.FreeRegular X.S X.G X.L.groups := by
  rw [bare.groups]
  exact X.B.regular.free

end Cut
end TriangleFree.Search

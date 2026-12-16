-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Position
public import TriangleFree.UpperBound

@[expose] public section

/-!
A forward contraction preserves the full upper bound, keeps each
old row at its charge, and records the exact projection and target
disagreements of the new position. No bound on the number of active
or absorbed centers occurs in this transition.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
noncomputable section

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) (T : X.L.Round k)

structure Step (Y : Position W D K) (r : Port n m) : Prop where
  pos : 0 < k
  allowed : T.Allowed X.A X.c X.S X.current
  layout : Y.L = T.next pos
  sites : Y.B.f = T.mapped X.A X.B.f
  labels : Y.B.frame.lab = T.renew X.B.frame.lab X.bits
  domain : Y.S = T.dom X.A X.S
  stored : Y.G = T.frozenScore X.A X.S X.G X.p Y.p
  prices : T.Retains pos X.p Y.p
  assignment : Y.A = T.project X.A X.A
  row : Y.H = insert (T.newRow X.B X.A X.c) X.H
  new : T.newRow X.B X.A X.c ∉ X.H
  fees : ∀ s ∈ X.H, Y.payment.fee s = X.payment.fee s
  raw : ∀ v U, priced K Y.H Y.B.π Y.B.fee v U = priced K X.H X.B.π X.B.fee v U +
    priceScore (X.p - Y.p) v (X.B.f v U)
  cap : Y.value = X.value
  smaller : Y.L.count < X.L.count
  root : r ∈ T.fresh
  zero : ∀ a ∈ T.fresh, Y.A a.1 a.2 = false
  marks : ∀ a, Y.L.marked a → (Y.A a.1 a.2 ≠ Y.c a ↔ a = r)
  centers : ∀ g ∈ T.untouched, ∀ a ∈ g, Y.c a = X.c a
  ordinary : ∀ a : Port n m, Y.A a.1 a.2 ≠ Y.A (Y.L.wire a).1 (Y.L.wire a).2 ↔
    T.away a ∧ X.A a.1 a.2 ≠ X.A (X.L.wire a).1 (X.L.wire a).2

theorem contract (ok : T.Allowed X.A X.c X.S X.current) (r : Port n m) (hr : r ∈ T.fresh) :
    ∃ Y, X.Step T Y r := by
  obtain ⟨q,funds⟩ := T.retain ok.pos X.now.funds
  obtain ⟨F⟩ := X.B.fund funds.old
  obtain ⟨B',proj,labels,_,frozen,raw⟩ := X.B.compress T ok X.now funds F
  obtain ⟨c',active,hit,keep⟩ := T.new_active ok X.now funds r hr
  let Y : Position W D K := ⟨_,_,_,_,B',q,_,c',active⟩
  have old := (X.B.same_fees T ok funds F X.payment B' labels frozen Y.payment).1
  have bound := X.B.same_bound T ok X.now funds F X.payment B' labels frozen Y.payment
  exact ⟨Y,ok.pos,ok,rfl,proj,labels,rfl,rfl,funds,rfl,rfl,
    T.fresh_new X.B.frame X.bits ok.pos ok.gate ok.across ok.last,old,
    fun v U => (congrFun (congrFun raw v) U).trans (F.full v U),bound,
    T.count_lt ok.pos,hr,T.install_zero X.A ok.gate X.c X.now.single ok.across ok.survive,
    hit,keep,T.install_ordinary ok.pos X.A⟩

namespace Step
variable {X T} {Y : Position W D K} {r : Port n m} (step : X.Step T Y r)

include step

theorem fresh (positive : X.Positive) : Y.Fresh := by
  refine ⟨T.fresh,by rw [step.layout]; exact (T.mem_next step.pos).mpr (.inl rfl),
    fun a ha => ⟨step.prices.fresh a ha,step.zero a ha⟩,?_⟩
  intro a ha no
  refine ⟨?_,not_ne_iff.mp fun bad => no ((step.marks a ha).mp bad ▸ step.root)⟩
  rw [step.layout] at ha
  obtain ⟨g,hg,h⟩ := ha
  have old := ((T.mem_next step.pos).mp hg).resolve_left (fun e => no (e ▸ h))
  rw [step.prices.keep a (T.untouched_away old h) no]
  exact positive a ⟨g,(T.mem_untouched.mp old).1,h⟩

theorem size : Y.H.card = X.H.card + 1 := by
  rw [step.row,Finset.card_insert_of_notMem step.new]

theorem local_maximum (v : Fin n) : Y.current v (Y.A v) = X.current v (X.A v) := by
  unfold current
  rw [step.stored,step.assignment]
  exact ((T.freeze_score X.A X.S X.G X.p Y.p step.prices.hidden v).tight (X.now.peak v)).2

end Step

/-- Change the live prices and maximizing words without touching the
stored projections, frozen prices or history. -/
def refresh {p A c} (act : Active X.L X.S X.G p A c) : Position W D K :=
  { X with p := p, A := A, c := c, now := act }

/-- Count a stack of insertions without any intervening expansion. -/
inductive Stack (X : Position W D K) : Position W D K → ℕ → Prop
  | start : Stack X X 0
  | move {i p A c} {Y : Position W D K} (prev : Stack X Y i)
      (act : Active Y.L Y.S Y.G p A c) : Stack X (Y.refresh act) i
  | push {i k} {Y Z : Position W D K} {T : Y.L.Round k} {r}
      (prev : Stack X Y i) (step : Y.Step T Z r) : Stack X Z (i+1)

theorem Stack.accounting {X Y : Position W D K} {i} (h : Stack X Y i) :
    Y.L.count + i ≤ X.L.count ∧ Y.H.card = X.H.card + i := by
  induction h with
  | start => simp
  | move _ _ ih => exact ih
  | push _ step ih =>
    rw [step.size,ih.2]
    have := step.smaller
    exact ⟨by omega,by omega⟩

theorem Stack.length {X Y : Position W D K} {i} (h : Stack X Y i) : i ≤ n*m :=
  (Nat.le_add_left _ _).trans (h.accounting.1.trans X.L.count_le)

end
end TriangleFree.Search.Position

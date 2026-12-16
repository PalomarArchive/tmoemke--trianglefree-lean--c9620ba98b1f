-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBuild
public import TriangleFree.CertRigid
public import TriangleFree.LiveBare
public import TriangleFree.DecodeGate

@[expose] public section

/-!
A cut in a reordered contraction history. The bits name the original
visits and their polarities. They need no longer maximize the table at
this cut. Only the prices must be funded. Real search positions are
recovered separately, with explicit proofs of attainment.
-/
namespace TriangleFree.Search
open TriangleFree.Dual
noncomputable section

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}

structure Light (L : Layout (Port n m)) (S : Domain n m) (G : Table n m ℝ)
    (p : Port n m → ℝ) (A : Assignment n m) (c : Port n m → Bool) : Prop where
  funds : Funded L p

structure Cut (W : Wires n m) (D : Domain n m) (K : Table n m ℝ) where
  L : Layout (Port n m)
  S : Domain n m
  G : Table n m ℝ
  H : Family n m
  B : Stored W D K L S G H
  p : Port n m → ℝ
  A : Assignment n m
  c : Port n m → Bool
  now : Light L S G p A c


def Position.cut (X : Position W D K) : Cut W D K :=
  ⟨X.L,X.S,X.G,X.H,X.B,X.p,X.A,X.c,⟨X.now.funds⟩⟩

namespace Cut

variable (X : Cut W D K)

def current := shift X.G X.p

def bits := directions X.A X.c

def payment : X.B.Payment X.p := Classical.choice (X.B.fund X.now.funds)

def paid := priced K X.H X.payment.π X.payment.fee

def Positive : Prop := ∀ a, X.L.marked a → 0 < X.p a

def Witnessed : Prop := ∀ p : Port n m, X.L.marked p →
  ∃ U, MaxWord (D p.1) (X.paid p.1) U ∧ X.B.f p.1 U p.2 = false

theorem regular : X.L.Regular X.S X.current := X.B.upper X.now.funds.legal

theorem exchange (v) : Exchange (X.S v) (X.current v) :=
  shift_exchange X.B.exchange X.p v

structure Bare (P : Cut W D K) : Prop where
  empty : P.H = ∅
  groups : P.L.groups = ∅
  identity : ∀ A, P.B.project A = A
  wire : P.L.wire = W.rev


def refresh {p A c} (act : Light X.L X.S X.G p A c) : Cut W D K :=
  { X with p := p, A := A, c := c, now := act }

def realize {p A c} (act : Active X.L X.S X.G p A c) : Position W D K :=
  ⟨_,_,_,_,X.B,p,A,c,act⟩

variable (T : X.L.Round k)

structure Allowed (q : Port n m → ℝ) : Prop where
  gate : T.AtGates
  last : T.Last X.bits
  across : T.Across X.bits
  certified : T.Certified X.A X.S (shift X.G (X.p-q)) X.c

structure Step (Y : Cut W D K) (r : Port n m) : Prop where
  pos : 0 < k
  allowed : X.Allowed T Y.p
  layout : Y.L = T.next pos
  sites : Y.B.f = T.mapped X.A X.B.f
  labels : Y.B.frame.lab = T.renew X.B.frame.lab X.bits
  domain : Y.S = T.dom X.A X.S
  stored : ∀ v U, U ∈ Y.S v → Y.G v U = T.frozenScore X.A X.S X.G X.p Y.p v U
  prices : T.Retains pos X.p Y.p
  row : Y.H = insert (T.newRow X.B X.A X.c) X.H
  new : T.newRow X.B X.A X.c ∉ X.H
  fees : ∀ s ∈ X.H, Y.payment.fee s = X.payment.fee s
  raw : ∀ v U, priced K Y.H Y.B.π Y.B.fee v U = priced K X.H X.B.π X.B.fee v U +
    priceScore (X.p - Y.p) v (X.B.f v U)
  smaller : Y.L.count < X.L.count
  root : r ∈ T.fresh
  test : ∀ v, ∀ s ∈ T.sites X.A v, ∃ B C, X.B.f v C = flip (X.B.f v B) s.i s.j

theorem Step.size {X : Cut W D K} {T : X.L.Round k} {Y : Cut W D K} {r : Port n m}
    (step : X.Step T Y r) : Y.H.card = X.H.card + 1 := by
  rw [step.row,Finset.card_insert_of_notMem step.new]

inductive Stack (X : Cut W D K) : Cut W D K → ℕ → Prop
  | start : Stack X X 0
  | move {i p A c} {Y : Cut W D K} (prev : Stack X Y i)
      (act : Light Y.L Y.S Y.G p A c) : Stack X (Y.refresh act) i
  | push {i k} {Y Z : Cut W D K} {T : Y.L.Round k} {r}
      (prev : Stack X Y i) (step : Y.Step T Z r) : Stack X Z (i+1)

theorem Stack.accounting {X Y : Cut W D K} {i} (h : Stack X Y i) :
    Y.L.count + i ≤ X.L.count ∧ Y.H.card = X.H.card + i := by
  induction h with
  | start => simp
  | move _ _ ih => exact ih
  | push _ step ih =>
    rw [step.size,ih.2]
    have := step.smaller
    exact ⟨by omega,by omega⟩

theorem Stack.length {X Y : Cut W D K} {i} (h : Stack X Y i) : i ≤ n*m :=
  (Nat.le_add_left _ _).trans (h.accounting.1.trans X.L.count_le)


end Cut

theorem Position.Bare.cut {X : Position W D K} (h : X.Bare) : X.cut.Bare :=
  ⟨h.empty,h.groups,h.identity,h.wire⟩

end
end TriangleFree.Search

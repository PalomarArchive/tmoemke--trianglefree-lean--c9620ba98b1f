-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Compress

@[expose] public section

/-!
A position has a fixed original system, current gate tables, and an
attaining projection between the two. The charges stored in the
original tables and those on the live marks are kept separate.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}

structure Position (W : Wires n m) (D : Domain n m) (K : Table n m ℝ) where
  L : Layout (Port n m)
  S : Domain n m
  G : Table n m ℝ
  H : Family n m
  B : Stored W D K L S G H
  p : Port n m → ℝ
  A : Assignment n m
  c : Port n m → Bool
  now : Active L S G p A c

namespace Position
noncomputable section
variable (X : Position W D K)

def current := shift X.G X.p

def bits := directions X.A X.c

def turn := X.L.turn (Link X.S X.current X.A) X.bits

def payment : X.B.Payment X.p := Classical.choice (X.B.fund X.now.funds)

def value := eval X.A X.current - ∑ r ∈ X.H, X.payment.fee r

theorem valid : ValidRows W X.H := X.B.rows

theorem bound {μ : Table n m ℝ} (law : Admissible W D X.H μ) :
    expect D μ K ≤ X.value := X.payment.bound X.now.peak law

theorem regular : X.L.Regular X.S X.current := X.B.upper X.now.funds.legal

theorem generic : Generic X.turn (fun z => CycleOdd.sgn (X.bits z)) X.L.mate :=
  X.regular.generic X.now.peak X.c

theorem exchange (v) : Exchange (X.S v) (X.current v) :=
  shift_exchange X.B.exchange X.p v

theorem lift :
    ∃ Y : Assignment n m,
      (∀ v, MaxWord (D v) (priced K X.H X.payment.π X.payment.fee v) (Y v)) ∧
      (∀ v, X.B.f v (Y v) = X.A v) ∧
      ∀ v, priced K X.H X.payment.π X.payment.fee v (Y v) = X.current v (X.A v) :=
  X.payment.lift X.now.peak

def Positive : Prop := ∀ a, X.L.marked a → 0 < X.p a

def Ordinary : Prop := X.Positive ∧ (∀ a, X.L.marked a → X.A a.1 a.2 = X.c a) ∧
  ∃ a : Port n m, X.A a.1 a.2 ≠ X.A (X.L.wire a).1 (X.L.wire a).2

/-- All other centers agree and have positive charges. The fresh
row is zero at the reference and the selected mark is its only fault. -/
def Fresh : Prop :=
  ∃ g ∈ X.L.groups, (∀ a ∈ g, X.p a = 0 ∧ X.A a.1 a.2 = false) ∧
    ∀ a, X.L.marked a → a ∉ g → 0 < X.p a ∧ X.A a.1 a.2 = X.c a

theorem cut_off (fresh : X.Fresh) :
    ∃ r ∈ X.H, X.payment.fee r = 0 ∧
      ∃ Y : Assignment n m,
        (∀ v, MaxWord (D v) (priced K X.H X.payment.π X.payment.fee v) (Y v)) ∧
        (∀ t ∈ r, readTest Y t = 0) ∧ ¬Agrees W Y := by
  obtain ⟨g,hg,zero,_⟩ := fresh
  obtain ⟨a,ha⟩ := X.L.present g hg
  obtain ⟨Y,best,proj,_⟩ := X.lift
  have none (t) (ht : t ∈ g.image X.B.frame.lab) : readTest Y t = 0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    have live := X.L.live_mark hg hp
    rw [readTest,X.B.frame.gate p live,X.B.frame.reads p live,proj,(zero p hp).2]
    rfl
  have mem := X.B.frame.old g hg
  refine ⟨_,mem,(X.payment.live g hg a ha).trans (zero a ha).1,Y,best,none,?_⟩
  intro agree
  obtain ⟨t,ht,one⟩ := row_has_one (X.valid.2 _ mem) agree
  exact one_ne_zero (one.symm.trans (none _ ht))

end
end Position
end TriangleFree.Search

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Project
public import TriangleFree.RoundNext
public import TriangleFree.Installation
public import TriangleFree.FirstRow

@[expose] public section

/-!
The live arguments of a projected gate retain their meanings as
parity tests on the original gate. A center port uses the same
test as the real end of its wire.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual
open scoped Classical
noncomputable section

variable {P : Type*}

def live (L : Layout P) (p : P) := L.mate (.inl p) ≠ .inl p

theorem live_iff (L : Layout P) (p : P) :
    L.live p ↔ L.marked p ∨ L.wire p ≠ p := by
  by_cases h : L.marked p <;> simp [live,mate,h]

theorem live_mark (L : Layout P) {g : Finset P} (hg : g ∈ L.groups) {p : P} (hp : p ∈ g) :
    L.live p := (L.live_iff _).mpr (.inl ⟨_,hg,hp⟩)

variable {n m k : ℕ}

abbrev MapAt (n m : ℕ) := Fin n → Word m → Word m

structure Frame (W : Wires n m) (H : Family n m) (L : Layout (Port n m))
    (f : MapAt n m) where
  A : Row n m
  hist : History W H A
  size : ∀ t ∈ A, t.2.1.Nonempty
  lab : Port n m → Test n m
  mem : ∀ p, L.live p → lab p ∈ A
  gate : ∀ p, L.live p → (lab p).1 = p.1
  inj : ∀ p q, L.live p → L.live q → lab p = lab q → p = q
  reads : ∀ p, L.live p → ∀ X, result (lab p) X = if f p.1 X p.2 then 1 else 0
  paired : ∀ Y, Agrees W Y → ∀ p, readTest Y (lab p) = readTest Y (lab (L.wire p))
  old : ∀ g ∈ L.groups, g.image lab ∈ H

namespace Round

variable {L : Layout (Port n m)} (T : L.Round k) (lab : Port n m → Test n m)
    (b : Port n m ⊕ Port n m → Bool)

def label (z : Port n m ⊕ Port n m) : Test n m := Sum.elim lab lab z

def ref (b : Port n m ⊕ Port n m → Bool) (z : Port n m ⊕ Port n m) : ZMod 2 :=
  if b z then 1 else 0

def merged (i : Fin k) := joinTest (label lab (T.C.left i)) (label lab (T.C.right i))
    (ref b (T.C.left i) + ref b (T.C.right i))

def renew (p : Port n m) :=
  if h : ∃ i, T.C.left i = .inl p then T.merged lab b h.choose else lab p

def out (i : Fin k) := (T.groupPart i).image (T.renew lab b)

def mapped (A : Assignment n m) (f : MapAt n m) : MapAt n m :=
  fun v => T.proj A v ∘ f v

def AtGates := ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q → p.1 = q.1

def Across := ∀ i p q, T.C.left i = .inr p → T.C.right i = .inr q → b (.inr p) ≠ b (.inr q)

def Last := ∀ i, b (T.C.right i) ≠ b (L.mate (T.C.right i)) ↔ i.val + 1 = k

theorem renew_left {i p} (h : T.C.left i = .inl p) :
    T.renew lab b p = T.merged lab b i := by
  have e : ∃ j, T.C.left j = .inl p := ⟨i,h⟩
  rw [renew,dite_eq_left e,T.C.left_inj (e.choose_spec.trans h.symm)]

theorem renew_away {p} (h : T.away p) : T.renew lab b p = lab p :=
  dite_eq_right fun ⟨i,e⟩ => (h i).1 e.symm

end Round
end
end TriangleFree.Search.Layout

-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBase

/-! # Finite plans for exact linear comparisons

A request asks whether an integer linear form on the real input is
nonnegative. The resource certificate checks both successors of every
request, including answers inconsistent with any actual real input.
-/

@[expose] public section
namespace StrongFace

noncomputable def signOracle {m : ℕ} (w : R m) (z : Z m) : Bool :=
  decide (0 ≤ val w z)

inductive SignPlan (m : ℕ) (α : Type) where
  | ret (result : α)
  | ask (z : Z m) (next : Bool → SignPlan m α)

namespace SignPlan

variable {m : ℕ} {α β : Type}

def run (oracle : Z m → Bool) : SignPlan m α → α
  | .ret a => a
  | .ask z next => run oracle (next (oracle z))

def bind (p : SignPlan m α) (f : α → SignPlan m β) : SignPlan m β :=
  match p with
  | .ret a => f a
  | .ask z next => .ask z fun b => (next b).bind f

@[simp] theorem run_bind (oracle : Z m → Bool) (p : SignPlan m α) (f : α → SignPlan m β) :
    run oracle (p.bind f) = run oracle (f (run oracle p)) := by
  induction p with
  | ret => rfl
  | ask z next ih => exact ih (oracle z)

/-- Postcondition, maximum query magnitude and maximum number of requests. -/
def Valid (B : ℤ) (k : ℕ) (P : α → Prop) (p : SignPlan m α) : Prop :=
  match p with
  | .ret a => P a
  | .ask z next => Bdd z B ∧ 0 < k ∧ ∀ b, Valid B (k-1) P (next b)

def Safe (B : ℤ) (k : ℕ) (p : SignPlan m α) : Prop :=
  Valid B k (fun _ => True) p

variable {B B' : ℤ} {k l : ℕ} {p : SignPlan m α} {f : α → SignPlan m β}
  {P : α → Prop} {Q : β → Prop}

theorem Valid.mono (h : Valid B k P p) (hB : B ≤ B') (hk : k ≤ l) :
    Valid B' l P p := by
  induction p generalizing k l with
  | ret => exact h
  | ask z next ih =>
    rw [Valid] at h ⊢
    exact ⟨fun i => (h.1 i).trans hB, h.2.1.trans_le hk,
      fun b => ih b (h.2.2 b) (Nat.sub_le_sub_right hk 1)⟩

theorem Valid.bind (h : Valid B k P p) (hf : ∀ a, P a → Valid B l Q (f a)) :
    Valid B (k+l) Q (p.bind f) := by
  induction p generalizing k with
  | ret a => exact (hf a h).mono le_rfl (Nat.le_add_left _ _)
  | ask z next ih =>
    rw [Valid] at h
    rw [bind, Valid]
    refine ⟨h.1, by omega, fun b => ?_⟩
    rw [show k+l-1 = k-1+l by omega]
    exact ih b (h.2.2 b)

theorem Safe.ret (B : ℤ) (k : ℕ) (a : α) : Safe B k (SignPlan.ret (m := m) a) := by
  exact True.intro

theorem Safe.bind (h : Safe B k p) (hf : ∀ a, Safe B l (f a)) :
    Safe B (k+l) (p.bind f) :=
  Valid.bind h (fun a _ => hf a)

theorem Safe.mono (h : Safe B k p) (hB : B ≤ B') (hk : k ≤ l) :
    Safe B' l p := Valid.mono h hB hk

end SignPlan
end StrongFace

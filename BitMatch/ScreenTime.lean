-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import Lean.Elab.Tactic

@[expose] public section

/-! Composition rules for the graph scans. The input and output types
fix one encoding each, so all natural addresses are unary, and signed
sums are binary. Every rule constructs a multitape certificate. -/
namespace BitMatch.Scan
open Turing.MultiTapeTM ComputableInPolyTime

class Code (α : Type) where
  enc : α ↪ List Bool
export Code (enc)

instance : Code ℕ := ⟨encUnary⟩
instance : Code ℤ := ⟨encIntBin⟩
instance : Code Bool := ⟨encBool⟩
instance {α : Type} [Code α] : Code (List α) := ⟨encList enc⟩
instance {α β : Type} [Code α] [Code β] : Code (α × β) := ⟨encProd enc enc⟩

variable {α β γ : Type} [Code α] [Code β] [Code γ]
def Timed (f : α → β) := ComputableInPolyTime f enc enc

theorem Timed.comp {f : α → β} {g : γ → α} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => f (g x)) := ComputableInPolyTime.comp hf hg

theorem now : Timed (fun x : α => x) := id'
theorem hold (b : β) : Timed (fun _ : α => b) := const b

theorem one {f : α → β × γ} (hf : Timed f) : Timed (fun x => (f x).1) := fst' hf
theorem two {f : α → β × γ} (hf : Timed f) : Timed (fun x => (f x).2) := snd' hf
theorem pair {f : α → β} {g : α → γ} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => (f x, g x)) := prod hf hg
theorem iteB {f g : α → β} {h : α → Bool} (hh : Timed h) (hf : Timed f) (hg : Timed g) :
    Timed (fun x => if h x then f x else g x) := ComputableInPolyTime.ite hh hf hg
theorem eqB [DecidableEq β] {f g : α → β} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => decide (f x = g x)) := decide_eq' hf hg
theorem andB {f g : α → Bool} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => f x && g x) := bool_and.comp (prod hf hg)
theorem orB {f g : α → Bool} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => f x || g x) := bool_or.comp (prod hf hg)
theorem notB {f : α → Bool} (hf : Timed f) :
    Timed (fun x => !(f x)) := bool_not.comp hf

theorem leN {f g : α → ℕ} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => decide (f x ≤ g x)) := unary_le.comp (prod hf hg)
theorem ltN {f g : α → ℕ} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => decide (f x < g x)) := unary_lt.comp (prod hf hg)
theorem addN {f g : α → ℕ} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => f x + g x) := unary_add.comp (prod hf hg)
theorem mulN {f g : α → ℕ} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => f x * g x) := unary_mul.comp (prod hf hg)
theorem modN {f g : α → ℕ} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => f x % g x) := unary_mod.comp (prod hf hg)
theorem toInt {f : α → ℕ} (hf : Timed f) :
    Timed (fun x => (f x : ℤ)) := intBin_natCast_unary.comp hf
theorem subI {f g : α → ℤ} (hf : Timed f) (hg : Timed g) :
    Timed (fun x => f x - g x) := intBin_sub.comp (prod hf hg)
theorem negI {f : α → ℤ} (hf : Timed f) :
    Timed (fun x => -f x) := intBin_neg.comp hf
theorem sumI {f : α → List ℤ} (hf : Timed f) :
    Timed (fun x => (f x).sum) := intBin_sum.comp hf
theorem indices {f : α → ℕ} (hf : Timed f) :
    Timed (fun x => List.range (f x)) := ComputableInPolyTime.range.comp hf

variable {xs : α → List β}
theorem atD (b : β) {f : α → ℕ} (hx : Timed xs) (hf : Timed f) :
    Timed (fun x => (xs x).getD (f x) b) := listGetDWithInput hx hf b
theorem sizeL (hx : Timed xs) : Timed (fun x => (xs x).length) :=
  (length_list enc).comp hx
theorem consL {f : α → β} (hf : Timed f) (hx : Timed xs) :
    Timed (fun x => f x :: xs x) := (cons enc).comp (prod hf hx)
theorem appendL {ys : α → List β} (hx : Timed xs) (hy : Timed ys) :
    Timed (fun x => xs x ++ ys x) := (listAppend enc).comp (prod hx hy)

variable {test : α → β → Bool}
theorem every (hx : Timed xs) (ht : Timed (fun z : α × β => test z.1 z.2)) :
    Timed (fun x => (xs x).all (test x)) := allWithInput (test := test) hx ht
theorem someL (hx : Timed xs) (ht : Timed (fun z : α × β => test z.1 z.2)) :
    Timed (fun x => (xs x).any (test x)) := anyWithInput (test := test) hx ht
theorem select (hx : Timed xs) (ht : Timed (fun z : α × β => test z.1 z.2)) :
    Timed (fun x => (xs x).filter (test x)) := filterWithInput (test := test) hx ht
theorem mapL {f : α → β → γ} (hx : Timed xs) (ht : Timed (fun z : α × β => f z.1 z.2)) :
    Timed (fun x => (xs x).map (f x)) := mapWithInput (f := f) hx ht
theorem flatL {f : α → β → List γ} (hx : Timed xs) (ht : Timed (fun z : α × β => f z.1 z.2)) :
    Timed (fun x => (xs x).flatMap (f x)) := flatMapWithInput (f := f) hx ht
theorem memL [DecidableEq β] {f : α → β} (hf : Timed f) (hx : Timed xs) :
    Timed (fun x => decide (f x ∈ xs x)) := by
  have t := someL (test := fun x a => decide (f x = a)) hx (eqB (hf.comp (one now)) (two now))
  convert t using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

open Lean Meta Elab Tactic in
elab "scan_step" : tactic => liftMetaTactic fun g => do
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOf ``Timed do throwError "expected Timed"
  let f := tgt.appArg!
  let body := (mkApp f (mkBVar 0)).headBeta.consumeMData
  let mut r := Name.anonymous
  if !body.hasLooseBVars then r := ``hold
  else if body.isBVar then r := ``now
  else
    r := match body.getAppFn.constName? with
    | some ``Prod.fst => ``one
    | some ``Prod.snd => ``two
    | some ``Prod.mk => ``pair
    | some ``Bool.and => ``andB
    | some ``Bool.or => ``orB
    | some ``Bool.not => ``notB
    | some ``_root_.ite => ``iteB
    | some ``Decidable.decide =>
      match body.getAppArgs[0]!.getAppFn.constName? with
      | some ``LT.lt => ``ltN
      | some ``LE.le => ``leN
      | some ``Eq => ``eqB
      | some ``Membership.mem => ``memL
      | _ => Name.anonymous
    | some ``HAdd.hAdd => ``addN
    | some ``HMul.hMul => ``mulN
    | some ``HMod.hMod => ``modN
    | some ``NatCast.natCast => ``toInt
    | some ``HSub.hSub => ``subI
    | some ``Neg.neg => ``negI
    | some ``List.sum => ``sumI
    | some ``List.range => ``indices
    | some ``List.getD => ``atD
    | some ``List.length => ``sizeL
    | some ``List.cons => ``consL
    | some ``HAppend.hAppend => ``appendL
    | some ``List.all => ``every
    | some ``List.any => ``someL
    | some ``List.filter => ``select
    | some ``List.map => ``mapL
    | some ``List.flatMap => ``flatL
    | _ => Name.anonymous
  if r.isAnonymous then throwError "unsupported {f}"
  g.apply (← mkConstWithFreshMVarLevels r)

macro "sc_time" hs:term:max* : tactic => `(tactic|
  with_reducible_and_instances
    repeat' first | scan_step | assumption $[| apply Timed.comp $hs]*)

end BitMatch.Scan

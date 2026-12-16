-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectBase

@[expose] public section

/-! Collapse all slots at one vertex into a pair of new bits. The
first new bit collects parity by successive XOR projections. The
second stays unchanged and allows the two even loads to be chosen
independently of the original number of occupied slots. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ}

theorem gather (A : Finset (Fin l)) :
    ∃ L : List (ParitySite (l+2)), ∀ X : Word (l+2),
      let Y := ParitySites.project L X
      (∀ i, Y (Fin.castAdd 2 i) = if i ∈ A then false else X (Fin.castAdd 2 i)) ∧
      Y (Fin.natAdd l (1 : Fin 2)) = X (Fin.natAdd l (1 : Fin 2)) ∧
      (Y (Fin.natAdd l (0 : Fin 2))).toNat =
        ((∑ i ∈ A, (X (Fin.castAdd 2 i)).toNat) + (X (Fin.natAdd l (0 : Fin 2))).toNat) % 2 := by
  have apart (i : Fin l) (k : Fin 2) : Fin.castAdd 2 i ≠ Fin.natAdd l k := by
    intro eq
    have h : i.val = l + k.val := congrArg Fin.val eq
    omega
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨[],fun X => ?_⟩
    simp [ParitySites.project,Nat.mod_eq_of_lt (X (Fin.natAdd l (0 : Fin 2))).toNat_lt]
  | @insert j A out ih =>
    obtain ⟨L,step⟩ := ih
    let s : ParitySite (l+2) := ⟨Fin.natAdd l 0,Fin.castAdd 2 j,(apart j 0).symm,false⟩
    refine ⟨s :: L,fun X => ?_⟩
    obtain ⟨old,last,first⟩ := step (s.project X)
    have keep (i : Fin l) (ne : i ≠ j) :
        s.project X (Fin.castAdd 2 i) = X (Fin.castAdd 2 i) :=
      s.outside X (apart i 0) (mt Fin.castAdd_inj.mp ne)
    have tail : s.project X (Fin.natAdd l (1 : Fin 2)) = X (Fin.natAdd l (1 : Fin 2)) :=
      s.outside X (fun eq => (show (1 : Fin 2) ≠ 0 by decide) (Fin.natAdd_injective 2 l eq))
        (apart j 1).symm
    refine ⟨?_,last.trans tail,first.trans ?_⟩
    · intro i
      refine (old i).trans ?_
      by_cases eq : i = j
      · subst i
        simp only [out,↓reduceIte,mem_insert_self]
        exact s.erased X
      simp only [keep i eq,mem_insert,eq,false_or]
    · have unchanged : (∑ i ∈ A, (s.project X (Fin.castAdd 2 i)).toNat) =
          ∑ i ∈ A, (X (Fin.castAdd 2 i)).toNat := by
        apply sum_congr rfl
        intro i hi
        rw [keep i (fun eq => out (eq ▸ hi))]
      have xor_nat : ∀ a b : Bool, (xor a b).toNat = (a.toNat + b.toNat) % 2 := by decide
      have mark : s.project X (Fin.natAdd l (0 : Fin 2)) =
          xor (X (Fin.natAdd l (0 : Fin 2))) (X (Fin.castAdd 2 j)) :=
        (s.mark X).trans (Bool.false_xor _)
      rw [unchanged,mark,xor_nat,Nat.add_mod_mod,sum_insert out]
      congr 1
      ac_rfl

theorem collapse (loc : Fin l → Fin n) (v : Fin n) :
    ∃ L : List (ParitySite (l+2)), ∀ (X : Word l) (t : Bool),
      let Y := ParitySites.project L (Fin.append X (fun _ : Fin 2 => t))
      (∀ w, w ≠ v → units (Fin.append loc (fun _ : Fin 2 => v)) Y w = units loc X w) ∧
      units (Fin.append loc (fun _ : Fin 2 => v)) Y v =
        (units loc X v + t.toNat) % 2 + t.toNat := by
  let A := univ.filter (fun i => loc i = v)
  obtain ⟨L,hL⟩ := gather A
  refine ⟨L,fun X t => ?_⟩
  let Z := Fin.append X (fun _ : Fin 2 => t)
  let Y := ParitySites.project L Z
  obtain ⟨old,last,first⟩ := hL Z
  have head (i : Fin l) :
      Y (Fin.castAdd 2 i) = if loc i = v then false else X i := by
    simpa only [A,Z,mem_filter,mem_univ,true_and,Fin.append_left] using old i
  have tail : Y (Fin.natAdd l (1 : Fin 2)) = t := by
    simpa only [Z,Fin.append_right] using last
  have mark : (Y (Fin.natAdd l (0 : Fin 2))).toNat = (units loc X v + t.toNat) % 2 := by
    simpa only [A,Z,Fin.append_left,Fin.append_right,sum_filter,units] using first
  constructor
  · intro w ne
    change units (Fin.append loc (fun _ : Fin 2 => v)) Y w = _
    rw [units,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,ne.symm,↓reduceIte,sum_const_zero,add_zero]
    apply sum_congr rfl
    intro i _
    by_cases hw : loc i = w
    · rw [head i]
      simp [hw,ne]
    simp [hw]
  change units (Fin.append loc (fun _ : Fin 2 => v)) Y v = _
  rw [units,Fin.sum_univ_add,Fin.sum_univ_two]
  simp only [Fin.append_left,Fin.append_right,↓reduceIte]
  have zero : (∑ i, if loc i = v then (Y (Fin.castAdd 2 i)).toNat else 0) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hv : loc i = v <;> simp [hv,head]
  rw [zero,zero_add,tail,mark]

end TriangleFree.Forest.Tag

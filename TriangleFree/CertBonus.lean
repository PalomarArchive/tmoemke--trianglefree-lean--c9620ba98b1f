-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReorderFiber
public import TriangleFree.LocalTrack

@[expose] public section

/-!
Each recorded output is an affine parity of the arguments at the cut.
To pull its support through one earlier projection, follow both children
to the retained slot. The erased slot makes no contribution, even when
another projection later reads that slot. No distinctness between sites
is required for the affine formula.
-/
namespace TriangleFree.Dual.Reorder
open TriangleFree.Search.Position.GateTrack (up)
noncomputable section

variable {m : ℕ}

def pull (s : ParitySite m) (C : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i => up s i ∈ C

@[simp] theorem mem_pull (s : ParitySite m) (C : Finset (Fin m)) (i : Fin m) :
    i ∈ pull s C ↔ up s i ∈ C := by simp [pull]

private theorem pull_eq (s : ParitySite m) (C : Finset (Fin m)) (X : Word m) :
    parity C (s.project X) = parity (pull s C) (s.project X) := by
  have as_sum (D : Finset (Fin m)) (W : Word m) :
      parity D W = ∑ i, if i ∈ D then (if W i then (1:ZMod 2) else 0) else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,parity]
  rw [as_sum,as_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i = s.j
  · simp [e,s.erased]
  have h : up s i = i := by
    by_cases h : i = s.i <;> simp [up,e,h]
  simp only [mem_pull,h]

private theorem pull_parity (s : ParitySite m) (C : Finset (Fin m)) (X : Word m) :
    parity C (s.project X) =
      (if s.i ∈ C then (if s.reference then 1 else 0) else 0) + parity (pull s C) X := by
  have both : ∀ t ∈ [s], t.i ∈ pull s C ↔ t.j ∈ pull s C := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    simp [up]
  obtain ⟨z,h⟩ := parity_offset (pull s C) both
  have eq (U : Word m) : parity C (s.project U) = z + parity (pull s C) U :=
    (pull_eq s C U).trans (h U)
  let O : Word m := fun _ => false
  have zero : parity (pull s C) O = 0 := by simp [parity,O]
  have atZero : parity C (s.project O) =
      (if s.i ∈ C then (if s.reference then 1 else 0) else 0) := by
    have only (i : Fin m) :
        (if s.project O i then (1:ZMod 2) else 0) =
          if i = s.i then (if s.reference then 1 else 0) else 0 := by
      by_cases hi : i = s.i
      · simp [hi,s.mark,O]
      by_cases hj : i = s.j
      · simp [hj,s.erased,s.distinct.symm]
      simp [hi,s.outside O hi hj,O]
    simp [parity,only]
  rw [eq,zero,add_zero] at atZero
  rw [eq,atZero]

def columns : (J : List (ParitySite m × ℝ)) → Fin J.length → Finset (Fin m)
  | [] => Fin.elim0
  | (s,_) :: J => Fin.cons {s.i,s.j} (fun t => pull s (columns J t))

def offsets : (J : List (ParitySite m × ℝ)) → Word J.length
  | [] => Fin.elim0
  | (s,_) :: J => Fin.cons s.reference
      (fun t => xor (offsets J t) (if s.i ∈ columns J t then s.reference else false))

def charges : (J : List (ParitySite m × ℝ)) → Prices ℝ J.length
  | [] => Fin.elim0
  | (_,r) :: J => Fin.cons r (charges J)

def total : List (ParitySite m × ℝ) → Word m → ℝ
  | [], _ => 0
  | (s,r) :: J, X => r * asScalar (s.project X s.i) + total J (s.project X)

def pathHeight : List (ParitySite m × ℝ) → Fin m → ℝ
  | [], _ => 0
  | (s,r) :: J, i => (if i = s.i ∨ i = s.j then r else 0) + pathHeight J (up s i)

variable (s : ParitySite m) (r : ℝ) (J : List (ParitySite m × ℝ))

theorem columns_zero (i : Fin m) :
    i ∈ columns ((s,r) :: J) 0 ↔ i = s.i ∨ i = s.j := by
  simp [columns]

theorem columns_succ (i : Fin m) (t : Fin J.length) :
    i ∈ columns ((s,r) :: J) t.succ ↔ up s i ∈ columns J t := by
  simp [columns]

theorem siteBit_zero (X : Word m) :
    siteBit (columns ((s,r) :: J)) (offsets ((s,r) :: J)) X 0 =
      if s.project X s.i then 1 else 0 := by
  simp only [siteBit,columns,offsets,Fin.cons_zero,parity,
    Finset.sum_insert (Finset.notMem_singleton.mpr s.distinct),Finset.sum_singleton,s.mark]
  exact (by decide : ∀ a b c : Bool, (if a then (1:ZMod 2) else 0) +
    ((if b then 1 else 0) + (if c then 1 else 0)) =
    (if xor a (xor b c) then 1 else 0)) _ _ _

theorem siteBit_succ (X : Word m) (t : Fin J.length) :
    siteBit (columns ((s,r) :: J)) (offsets ((s,r) :: J)) X t.succ =
      siteBit (columns J) (offsets J) (s.project X) t := by
  simp only [siteBit,columns,offsets,Fin.cons_succ,pull_parity,← add_assoc]
  by_cases h : s.i ∈ columns J t
  · simp only [h,↓reduceIte]
    exact congrArg (· + parity (pull s (columns J t)) X)
      ((by decide : ∀ a b : Bool, (if xor a b then (1:ZMod 2) else 0) =
        (if a then 1 else 0) + (if b then 1 else 0)) _ _)
  simp [h]

private theorem split_sum (f : Fin ((s,r) :: J).length → ℝ) :
    ∑ t, f t = f 0 + ∑ t : Fin J.length, f t.succ := Fin.sum_univ_succ f

theorem bonus_eq (X : Word m) :
    bonus (columns J) (offsets J) (charges J) X = total J X := by
  induction J generalizing X with
  | nil => simp [bonus,total]
  | cons p J ih =>
    obtain ⟨s,r⟩ := p
    rw [bonus,split_sum,total,← ih,bonus]
    simp only [siteBit_zero,siteBit_succ,charges,Fin.cons_zero,Fin.cons_succ]
    cases e : s.project X s.i <;> simp [asScalar,ZMod.val_one]

theorem height_eq (i : Fin m) :
    height (columns J) (charges J) i = pathHeight J i := by
  induction J generalizing i with
  | nil => simp [height,pathHeight]
  | cons p J ih =>
    obtain ⟨s,r⟩ := p
    rw [height,split_sum,pathHeight,← ih,height]
    simp only [columns_zero,columns_succ,charges,Fin.cons_zero,Fin.cons_succ]

theorem charges_nonneg {J : List (ParitySite m × ℝ)} (h : ∀ p ∈ J, 0 ≤ p.2)
    (t : Fin J.length) : 0 ≤ charges J t := by
  induction J with
  | nil => exact Fin.elim0 t
  | cons p J ih =>
    obtain ⟨s,r⟩ := p
    refine Fin.cases ?_ (fun u => ?_) t
    · simpa [charges] using h (s,r) List.mem_cons_self
    simpa [charges] using ih (fun p hp => h _ (List.mem_cons_of_mem _ hp)) u

end
end TriangleFree.Dual.Reorder

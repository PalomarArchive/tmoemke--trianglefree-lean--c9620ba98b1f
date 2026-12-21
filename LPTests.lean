-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP
meta import RationalLP

/-! Regression checks for zero-dimensional and signed rational systems. -/
namespace RationalLP.Tests

theorem impossible : idecide (0,[([], -1)]) ≠ true := by
  let A : Fin 1 → Fin 0 → ℤ := fun _ _ => 0
  let b : Fin 1 → ℤ := fun _ => -1
  have t := idecide_spec A b
  intro h
  obtain ⟨x,hx⟩ := t.mp (by simpa [A,b,List.ofFn_succ] using h)
  have h0 := hx 0
  norm_num [b] at h0

theorem negative_solution : idecide (1,[([2], -3)]) = true := by
  let A : Fin 1 → Fin 1 → ℤ := fun _ _ => 2
  let b : Fin 1 → ℤ := fun _ => -3
  have h := (idecide_spec A b).mpr ⟨fun _ => -3/2, by intro i; norm_num [A,b]⟩
  simpa [A,b,List.ofFn_succ] using h

-- First coordinate t is positive, even if the original dimension is zero.
#guard Inequality.compile (0,[]) = [[1]]
#guard Inequality.compile (0,[([], -1)]) = [[1],[-5]]
#guard Inequality.compile (1,[([2], -3)]) = [[1,0],[-101,-68]]
#guard Inequality.scan [[1,0],[-101,-68]] [2,-3] = (true,[1])
#guard Inequality.scan [[1,0],[-101,-68]] [2,-2] = (false,[-101,-68])
#guard Inequality.scan [[1,0]] [0,1] = (false,[1,0])

theorem no_constraints :
    decideBits (input (fun (_ : Fin 0) (_ : Fin 0) => 0) (fun _ => 0)) = [true] :=
  (decideBits_spec _ _).mpr ⟨fun _ => 0,fun i => Fin.elim0 i⟩

theorem signed_unbounded :
    decideBits (input (fun (_ : Fin 1) (_ : Fin 1) => 2/3) (fun _ => -1/2)) = [true] := by
  refine (decideBits_spec _ _).mpr ⟨fun _ => -3/4,?_⟩
  intro i
  norm_num

theorem rational_infeasible :
    decideBits (input (fun (_ : Fin 1) (_ : Fin 0) => 0) (fun _ => -1/5)) = [false] := by
  have hn := (decideBits_spec (fun (_ : Fin 1) (_ : Fin 0) => 0) (fun _ => -1/5)).not.mpr (by
    rintro ⟨x,hx⟩
    have := hx 0
    norm_num at this)
  simp only [decideBits,List.cons.injEq,and_true,Bool.not_eq_true] at hn
  exact congrArg (fun u => [u]) hn

end RationalLP.Tests

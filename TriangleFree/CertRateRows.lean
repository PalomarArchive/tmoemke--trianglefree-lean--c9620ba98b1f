-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualMass

@[expose] public section

/-!
Recovering rational fees from the bound on admissible distributions.
Each inequality produced by elimination records nonnegative local
masses. The wire coefficients are their drift differences. The fee
coefficients are bounded above by their gains on the tight rows.
If all coefficients vanish, these masses define an admissible move.
-/
namespace TriangleFree.Dual.Rates

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {F : Table n m ℚ} {R T : Family n m}

abbrev Variables (n m : ℕ) := Port n m ⊕ Row n m

def tightRows (R : Family n m) (A : Assignment n m) : Family n m :=
  R.filter (fun r => eval A (rowScore r) = (1 : ℚ))

def Witness (W : Wires n m) (S : Domain n m) (A : Assignment n m)
    (F : Table n m ℚ) (T : Family n m) (c : Variables n m → ℚ) (d : ℚ) : Prop :=
  ∃ α : Table n m ℚ, (∀ v, ∀ U ∈ S v, 0 ≤ α v U) ∧
    (∀ p, c (.inl p) = drift S A α p - drift S A α (W.rev p)) ∧
    (∀ r ∈ T, c (.inr r) ≤ gain S A α (rowScore r)) ∧ d = -gain S A α F

theorem Witness.base (h : Exact W S F R A) (c d)
    (ok : Witness W S A F (tightRows R A) c d) (zero : c = 0) : 0 ≤ d := by
  obtain ⟨α,nn,dr,gr,rfl⟩ := ok
  subst c
  apply neg_nonneg.mpr
  refine gain_nonpos h h.2.1 (fun _ hb => h.optimal hb) ⟨nn,?_,?_⟩
  · intro p
    exact (sub_eq_zero.mp (dr p).symm).symm
  exact fun r hr one => gr r (Finset.mem_filter.mpr ⟨hr,one⟩)

private theorem add_change (S : Domain n m) (A : Assignment n m) (α β : Table n m ℚ)
    (a b : ℚ) (v) (f : Word m → ℚ) :
    change S A (fun w U => a * α w U + b * β w U) v f =
      a * change S A α v f + b * change S A β v f := by
  simp only [change,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

private theorem add_gain (S : Domain n m) (A : Assignment n m) (α β : Table n m ℚ)
    (a b : ℚ) (F : Table n m ℚ) :
    gain S A (fun w U => a * α w U + b * β w U) F =
      a * gain S A α F + b * gain S A β F := by
  simp only [gain,add_change,Finset.sum_add_distrib,Finset.mul_sum]

theorem Witness.closed (c d e f) (a b : ℚ)
    (hc : Witness W S A F T c d) (he : Witness W S A F T e f) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Witness W S A F T (fun j => a*c j + b*e j) (a*d+b*f) := by
  obtain ⟨α,nn,dr,gr,rfl⟩ := hc
  obtain ⟨β,nn',dr',gr',rfl⟩ := he
  refine ⟨fun w U => a * α w U + b * β w U,fun v U hU =>
    add_nonneg (mul_nonneg ha (nn v U hU)) (mul_nonneg hb (nn' v U hU)),?_,?_,?_⟩
  · intro p
    simp only [dr,dr',drift,add_change,mul_sub]
    ring
  · intro r hr
    rw [add_gain]
    exact add_le_add (mul_le_mul_of_nonneg_left (gr r hr) ha)
      (mul_le_mul_of_nonneg_left (gr' r hr) hb)
  rw [add_gain,mul_neg,mul_neg,neg_add]

def atom (v : Fin n) (U : Word m) : Table n m ℚ :=
  fun w V => if w = v then if V = U then 1 else 0 else 0

theorem atom_gain (S : Domain n m) (A : Assignment n m) (F : Table n m ℚ)
    {v : Fin n} {U : Word m} (h : U ∈ S v) :
    gain S A (atom v U) F = F v U - F v (A v) := by
  rw [gain,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · simp [change,atom,h,ite_mul]
  intro w _ ne
  simp [change,atom,ne]

def gate (W : Wires n m) (S : Domain n m) (A : Assignment n m)
    (F : Table n m ℚ) (T : Family n m) (v : Fin n) (U : Word m) :
    (Variables n m → ℚ) × ℚ :=
  let α := atom v U
  (Sum.elim (fun p => drift S A α p - drift S A α (W.rev p))
    (fun r => if r ∈ T then gain S A α (rowScore r) else 0), -gain S A α F)

def charge (r : Row n m) : (Variables n m → ℚ) × ℚ :=
  (fun j => if j = .inr r then -1 else 0, 0)

theorem Witness.gate_row (v : Fin n) (U : Word m) :
    Witness W S A F T (gate W S A F T v U).1 (gate W S A F T v U).2 := by
  refine ⟨atom v U,?_,fun _ => rfl,?_,rfl⟩
  · intro w X _
    unfold atom
    split_ifs <;> norm_num
  intro r hr
  simp [gate,hr]

theorem Witness.charge_row (r : Row n m) :
    Witness W S A F T (charge r).1 (charge r).2 := by
  refine ⟨0,fun _ _ _ => le_rfl,?_,?_,?_⟩
  · intro p
    simp [charge,drift,change]
  · intro t _
    simp [charge,gain,change]
    split <;> norm_num
  simp [charge,gain,change]

end TriangleFree.Dual.Rates

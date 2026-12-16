-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Valuation

@[expose] public section

/-!
The selected orientation lemma in Appendix "Ordering the contractions".
Use one occurrence per end of each cycle wire. At a site, a child bit
is 1 when it differs from the reference there. Number the visits to the
cycle starting just after its unique disagreement. Thus a common
physical change has the same sign at adjacent visits except across the
closing wire, where the signs differ.

A table may represent the product of the pre-contraction gates.
The exterior includes every bit that is not on this cycle. Prices are
adjusted by the terms being frozen. A zero-price variation uses finite
integer combinations of equal-price differences with exterior fixed
within each difference. The genericity hypothesis below concerns
*all* balanced variations of that form. It is local to the cut and
no perturbation construction or search is assumed in the proofs.
-/

namespace TriangleFree.Restore

variable {m n : ℕ}

abbrev Flow (n : ℕ) := Fin n → ℤ

/-- At each visit to the cycle, the two corrections have the same
coefficient in reference coordinates. -/
def Balanced (L R : Flow n) (start : ℤ) : Prop :=
  ∃ u : ℕ → ℤ, u 0 = start ∧ u n = -start ∧
    ∀ i : Fin n, L i = u i.val ∧ R i = u (i.val + 1)

def defect (L R : Flow n) : ℤ := ∑ i, (L i - R i)

def partialSum (L R : Flow n) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then L i - R i else 0

@[simp] theorem partialSum_zero (L R : Flow n) : partialSum L R 0 = 0 := by
  simp [partialSum]

theorem partialSum_end (L R : Flow n) : partialSum L R n = defect L R := by
  simp [partialSum, defect]

theorem partialSum_next (L R : Flow n) (i : Fin n) :
    partialSum L R (i.val + 1) = partialSum L R i.val + (L i - R i) := by
  have split (j : Fin n) :
      (if j.val < i.val + 1 then L j - R j else 0) =
      (if j.val < i.val then L j - R j else 0) + (if j = i then L i - R i else 0) := by
    by_cases h : j = i
    · simp [h]
    · have h' : j.val ≠ i.val := mt Fin.ext h
      simp only [h, ite_false, add_zero]
      split <;> split <;> omega
  simp only [partialSum, split, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The signed cycle equations, with a prescribed change at the
closing wire. In particular any even defect can be balanced. -/
theorem correct_iff (L R : Flow n) (a : ℤ) :
    (∃ z : Flow n, Balanced (L + z) (R + z) a) ↔ defect L R = a + a := by
  constructor
  · rintro ⟨z,u,h0,hn,h⟩
    have walk (k : ℕ) (hk : k ≤ n) : partialSum L R k = a - u k := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        let i : Fin n := ⟨k, hk⟩
        have h1 := (h i).1
        have h2 := (h i).2
        simp only [Pi.add_apply, i] at h1 h2
        rw [partialSum_next L R i, ih (by omega)]
        simp only [i]
        omega
    rw [← partialSum_end, walk n le_rfl, hn]
    omega
  · intro h
    let u := fun k => a - partialSum L R k
    refine ⟨fun i => u i.val - L i, u, by simp [u], ?_, ?_⟩
    · simp only [u, partialSum_end, h]
      omega
    · intro i
      simp only [Pi.add_apply, u, partialSum_next]
      omega

/-- A doubled difference whose original defect was odd forces odd
changes on all wires. This is the first exceptional step of a reversal
of a block at one height. -/
theorem double_forces_odd (L R : Flow n) (odd : Odd (defect L R)) :
    ∃ z : Flow n, Balanced (L + L + z) (R + R + z) (defect L R) ∧
      ∀ i, Odd (z i) ∧ Odd ((L + L + z) i) ∧ Odd ((R + R + z) i) := by
  have eq : defect (L + L) (R + R) = defect L R + defect L R := by
    unfold defect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    omega
  obtain ⟨z, hz⟩ := (correct_iff _ _ _).mpr eq
  refine ⟨z, hz, ?_⟩
  obtain ⟨u,h0,_,hu⟩ := hz
  have walk (k : ℕ) (hk : k ≤ n) : Odd (u k) := by
    induction k with
    | zero => rwa [h0]
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      have h1 := (hu i).1
      have h2 := (hu i).2
      simp only [Pi.add_apply, i] at h1 h2
      obtain ⟨a,ha⟩ := ih (by omega)
      exact ⟨a + R i - L i, by simp only [i]; omega⟩
  intro i
  rw [(hu i).1, (hu i).2]
  refine ⟨?_, walk _ i.isLt.le, walk _ i.isLt⟩
  obtain ⟨a,ha⟩ := walk _ i.isLt.le
  have h := (hu i).1
  simp only [Pi.add_apply] at h
  exact ⟨a-L i, by omega⟩

structure Cut (m n : ℕ) where
  words : Finset (Word m)
  score : Word m → ℚ
  exterior : Word m → Word m
  left : Word m → Word n
  right : Word m → Word n

def delta (X Y : Word n) : Flow n :=
  fun i => (if X i then 1 else 0) - (if Y i then 1 else 0)

def unitAt (p : Fin n) : Flow n := fun i => if i = p then 1 else 0

namespace Cut

variable (C : Cut m n)

def mark (X : Word m) (i : Fin n) : Bool := C.left X i != C.right X i

def SameValue (X Y : Word m) : Prop :=
  X ∈ C.words ∧ Y ∈ C.words ∧ C.exterior X = C.exterior Y ∧ C.score X = C.score Y

/-- Generator pairs may have different exterior words from one another. -/
inductive Variation : Flow n → Flow n → Prop where
  | zero : Variation 0 0
  | pair (X Y : Word m) (same : C.SameValue X Y) :
      Variation (delta (C.left X) (C.left Y)) (delta (C.right X) (C.right Y))
  | add {L R L' R' : Flow n} : Variation L R → Variation L' R' →
      Variation (L + L') (R + R')
  | scale {L R : Flow n} (k : ℤ) : Variation L R → Variation (k • L) (k • R)

def Certified : Prop :=
  ∀ p : Fin n, ∃ X Y, C.SameValue X Y ∧
    delta (C.left X) (C.left Y) = unitAt p ∧
    delta (C.right X) (C.right Y) = unitAt p

def Generic : Prop := ∀ L R a, C.Variation L R → Balanced L R a →
  Even a ∧ ∀ i, Even (L i) ∧ Even (R i)

theorem isolated (cert : C.Certified) (z : Flow n) : C.Variation z z := by
  let v : Fin n → Flow n := fun i => z i • unitAt i
  have move (s : Finset (Fin n)) :
      C.Variation (∑ i ∈ s, v i) (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Variation.zero (C := C))
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp]
      obtain ⟨X,Y,h,hl,hr⟩ := cert p
      have hxy := Variation.pair X Y h
      rw [hl,hr] at hxy
      exact .add (.scale (z p) hxy) ih
  have total : (∑ i, v i) = z := by
    funext j
    have action (s : Finset (Fin n)) : (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih => simp [Finset.sum_insert, hp, ih]
    rw [action]
    simp [v, unitAt, mul_ite]
  simpa only [total] using move Finset.univ

/-- Doubling works without any condition on the parity of the initial
difference. After undoing that doubling, the normalized defect is even.
Correcting the original variation shows it is divisible by four. -/
theorem constraints (cert : C.Certified) (gen : C.Generic)
    {L R : Flow n} (var : C.Variation L R) :
    (∃ k : ℤ, defect L R = 4*k) ∧ ∀ i, Even (L i - R i) := by
  have he : Even (defect L R) := by
    by_contra hn
    obtain ⟨z,hz,_⟩ := double_forces_odd L R (Int.not_even_iff_odd.mp hn)
    exact hn (gen _ _ _ ((var.add var).add (C.isolated cert z)) hz).1
  obtain ⟨a,ha⟩ := he
  obtain ⟨z,hz⟩ := (correct_iff L R a).mpr ha
  obtain ⟨⟨k,hk⟩,h⟩ := gen _ _ _ (var.add (C.isolated cert z)) hz
  refine ⟨⟨k, by omega⟩, ?_⟩
  intro i
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h i
  simp only [Pi.add_apply] at hp hq
  exact ⟨p-q, by omega⟩

/-- No equal-value transfer between distinct fresh sites of one certified cycle. -/
theorem no_transfer (cert : C.Certified) (gen : C.Generic)
    {X Y : Word m} (same : C.SameValue X Y) :
    C.mark X = C.mark Y := by
  funext i
  have he := (C.constraints cert gen (.pair X Y same)).2 i
  unfold delta at he
  unfold mark
  cases h : C.left X i <;> cases k : C.left Y i <;>
    cases u : C.right X i <;> cases v : C.right Y i <;>
    simp [h,k,u,v] at he ⊢

theorem rigid (cert : C.Certified) (gen : C.Generic)
    {X Y : Word m} (same : C.SameValue X Y) {p : Fin n}
    (selected : C.mark X p = true)
    (rest : ∀ i, i ≠ p → C.mark X i = false ∨
        (C.left X i = C.left Y i ∧ C.right X i = C.right Y i)) :
    C.left X p = C.left Y p ∧ C.right X p = C.right Y p := by
  let L := delta (C.left X) (C.left Y)
  let R := delta (C.right X) (C.right Y)
  have marks := C.no_transfer cert gen same
  have zero (i : Fin n) (hi : i ≠ p) : L i - R i = 0 := by
    rcases rest i hi with hx | ⟨hl,hr⟩
    · have hy := (congrFun marks i).symm.trans hx
      simp [mark] at hx hy
      simp [L,R,delta,hx,hy]
    · simp [L,R,delta,hl,hr]
  have d : defect L R = L p - R p := by
    unfold defect
    exact Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun i _ hi => zero i hi
  obtain ⟨k,hk⟩ := (C.constraints cert gen (.pair X Y same)).1
  rw [d] at hk
  have hx := selected
  have hy := (congrFun marks p).symm.trans hx
  simp [mark] at hx hy
  simp only [L,R,delta] at hk
  cases a : C.left X p <;> cases b : C.right X p <;>
    cases c : C.left Y p <;> cases e : C.right Y p <;>
    simp [a,b,c,e] at hx hy hk ⊢ <;> omega

end Cut
end TriangleFree.Restore

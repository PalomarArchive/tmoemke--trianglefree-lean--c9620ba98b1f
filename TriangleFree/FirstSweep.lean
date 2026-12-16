-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Roots
public import TriangleFree.FirstPrice
public import TriangleFree.Advance

@[expose] public section

/-!
The first price movement at a contracted cycle. Each fresh mark can
serve as a root, and the sum of the resulting directions is safe.
On the old cycle the ordinary prices stay fixed. Its only moving
prices are due to the new center, whose charge grows at unit speed.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual
open scoped Classical

noncomputable section

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {G : Table n m ℝ}
    {D : Finset (Port n m)} (B : FirstCycle W S G D)

def slot (p : Port n m) : Option (Fin 1) :=
  if ∃ i, p = B.C.left i then some 0 else none

theorem slot_iff (p : Port n m) : B.slot p = some 0 ↔ ∃ i, p = B.C.left i := by
  simp [slot]

theorem slot_left (i : Fin B.k) : B.slot (B.C.left i) = some 0 :=
  (B.slot_iff _).mpr ⟨i,rfl⟩

def ordinary (p : Port n m) : ℝ :=
  if B.outside p then (∑ i, (B.net i).slope ℝ p) * directionSign (B.current p.1) p.2
  else 0

theorem ordinary_zero (i : Fin B.k) :
    B.ordinary (B.C.left i) = 0 ∧ B.ordinary (B.C.right i) = 0 := by
  have hl : ¬ B.outside (B.C.left i) := fun h => (h i).1 rfl
  have hr : ¬ B.outside (B.C.right i) := fun h => (h i).2 rfl
  simp [ordinary,hl,hr]

private theorem ordinary_exterior (p : Port n m) : B.outside (W.rev p) ↔ B.outside p := by
  exact ⟨fun h => by simpa only [W.inv p] using B.outside_mate h,B.outside_mate⟩

private theorem outside_nonroot {p : Port n m} (hp : B.outside p) (i : Fin B.k) :
    ¬ (B.net i).Root p := by
  change ¬ (p = B.C.left i ∨ p = W.rev (B.C.left i))
  refine not_or.mpr ⟨(hp i).1,?_⟩
  intro eq
  apply ((B.ordinary_exterior p).mpr hp i).1
  rw [eq,W.inv]

theorem ordinary_bad {p : Port n m} (bad : ¬ aligned W B.current p) :
    B.ordinary p = 0 := by
  by_cases hp : B.outside p
  · have zero (i : Fin B.k) : (B.net i).slope ℝ p = 0 :=
      Network.slope_bad (fun h => bad h.2) (B.outside_nonroot hp i)
    simp [ordinary,zero]
  simp [ordinary,hp]

theorem ordinary_skew (clear : ∀ i, ¬ (B.net i).Collision) (p : Port n m) :
    B.ordinary (W.rev p) = -B.ordinary p := by
  by_cases alignedHere : aligned W B.current p
  · by_cases off : B.outside p
    · have eq (i : Fin B.k) :
          (B.net i).slope ℝ (W.rev p) = -(B.net i).slope ℝ p :=
        Network.slope_pair (clear i) (p := p) ⟨off,alignedHere⟩
      unfold aligned at alignedHere
      simp only [ordinary,B.ordinary_exterior,ite_eq_left off,eq,Finset.sum_neg_distrib,
        directionSign,alignedHere,neg_mul]
    simp [ordinary,B.ordinary_exterior,off]
  have bad := mt (aligned_mate W B.current p).mp alignedHere
  rw [B.ordinary_bad bad,B.ordinary_bad alignedHere,neg_zero]

def sweep (clear : ∀ i, ¬ (B.net i).Collision) : Sweep ℝ n m 1 where
  wires := W
  slot := B.slot
  ordinary := B.ordinary
  skew := B.ordinary_skew clear
  fee _ := 0
  speed _ := 1

variable (clear : ∀ i, ¬ (B.net i).Collision)

theorem sweep_starts : (B.sweep clear).Starts := by
  simp [Sweep.Starts,sweep]

theorem sweep_root : (B.sweep clear).Root B.current := by
  refine Or.inr ⟨?_,0,rfl,?_,fun q h => (h (Subsingleton.elim _ _)).elim⟩
  · intro p
    by_cases h : aligned W B.current p
    · exact Or.inr h
    · exact Or.inl (B.ordinary_bad h)
  · apply Finset.sum_eq_zero
    intro p _
    change (if B.slot p = some 0 then asScalar (B.current p.1 p.2) else (0 : ℝ)) = 0
    simp only [B.slot_iff]
    split
    · next h =>
      obtain ⟨i,rfl⟩ := h
      simp [B.zero i,asScalar]
    · rfl

theorem sweep_prices (v : Fin n) :
    (B.sweep clear).prices v = B.C.firstPrice B.ordinary 1 v := by
  funext a
  simp only [Sweep.prices,sweep,CycleOdd.Trace.firstPrice,Fin.sum_univ_one,B.slot_iff]
  congr 1
  by_cases h : ∃ i, (v,a) = B.C.left i
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    simp [hi,B.C.left_inj.eq_iff]
  simp [show ∀ i, (v,a) ≠ B.C.left i from fun i e => h ⟨i,e⟩]

/-- On a left port only its own search contributes. The mate of
every other left root is a retired right port. -/
theorem left_sum (j : Fin B.k) :
    (∑ i, (B.net i).slope ℝ (B.C.left j)) = 1 := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact Network.slope_input (N := B.net j) (.start (.inl rfl))
  intro i _ ne
  apply Network.slope_bad
  · exact fun h => (h.1 j).1 rfl
  change ¬ (B.C.left j = B.C.left i ∨ B.C.left j = W.rev (B.C.left i))
  refine not_or.mpr ⟨fun h => ne (B.C.left_inj h).symm,?_⟩
  obtain ⟨a,rfl⟩ := CycleOdd.next_surjective B.k i
  rw [← B.C.wire,W.inv]
  exact B.C.separate j a

/-- Every port that can participate in a turn has the sum of the
individual search rates. A retired right port never occurs here. -/
theorem sweep_rate {p q : Port n m} (edge : Link B.dom B.score B.current p q) :
    TriangleFree.rate ((B.sweep clear).prices p.1) (B.current p.1) p.2 =
      ∑ i, (B.net i).slope ℝ p := by
  simp only [TriangleFree.rate,Sweep.prices,sweep,Fin.sum_univ_one,Prod.mk.eta]
  by_cases mark : B.slot p = some 0
  · obtain ⟨j,rfl⟩ := (B.slot_iff p).mp mark
    rw [B.left_sum,(B.ordinary_zero j).1]
    simp [mark,directionSign,B.zero j]
  have off : B.outside p := by
    intro j
    refine ⟨fun h => mark ((B.slot_iff p).mpr ⟨j,h⟩),?_⟩
    intro h
    subst p
    exact B.retired j q edge
  cases h : B.current p.1 p.2 <;> simp [mark,ordinary,ite_eq_left off,directionSign,h]

theorem sweep_safe (miss : ∀ i, ¬ (B.net i).Hit) :
    (B.sweep clear).Safe B.dom B.score B.current := by
  intro v i j turn
  have e : Link B.dom B.score B.current (v,i) (v,j) := ⟨rfl,turn⟩
  have left := B.sweep_rate clear e
  have right := B.sweep_rate clear e.symm
  dsimp only at left right
  rw [left,right,← Finset.sum_add_distrib]
  exact Finset.sum_nonpos fun a _ => Network.slope_safe (clear a) (miss a)
    (p := (v,i)) (q := (v,j)) e

end
end TriangleFree.Search.FirstCycle

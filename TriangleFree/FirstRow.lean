-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.History
public import TriangleFree.CycleOdd

@[expose] public section

/-!
The first contraction. A trace of distinct ports, with a unique
disagreement, gives a circuit on singleton tests. We perform all the
merges and keep the unused arguments visible, even at a gate visited
more than once.
-/
namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} (C : Trace W.rev k) (A : Assignment n m)

def primitive (p : Port n m) : Test n m := (p.1, {p.2}, false)

def reading (A : Assignment n m) (p : Port n m) : ZMod 2 :=
  if A p.1 p.2 then 1 else 0

@[simp] theorem read_primitive (p : Port n m) :
    readTest A (primitive p) = reading A p := by
  cases h : A p.1 p.2 <;> simp [readTest, primitive, reading, result, bias, parity,h]

theorem primitive_injective : Function.Injective (primitive (n := n) (m := m)) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  simpa [primitive] using h

def newMark (i : Fin k) : Test n m :=
  joinTest (primitive (C.left i)) (primitive (C.right i))
    (reading A (C.left i) + reading A (C.right i))

def markSet : Row n m := Finset.univ.image (C.newMark A)

def remaining : Row n m :=
  (Finset.univ.filter fun p => ∀ i, p ≠ C.left i ∧ p ≠ C.right i).image primitive

def visible : Row n m := C.markSet A ∪ C.remaining

abbrev AtGates : Prop := ∀ i, (C.left i).1 = (C.right i).1

abbrev Single : Prop :=
  ∃ i, A (C.right i).1 (C.right i).2 ≠ A (W.rev (C.right i)).1 (W.rev (C.right i)).2 ∧
    ∀ j, j ≠ i → A (C.right j).1 (C.right j).2 =
      A (W.rev (C.right j)).1 (W.rev (C.right j)).2

theorem distinct (same : C.AtGates) (i : Fin k) : (C.left i).2 ≠ (C.right i).2 :=
  fun eq => C.separate i i (Prod.ext (same i) eq)

theorem site_disjoint (same : C.AtGates) (i : Fin k) :
    Disjoint (primitive (C.left i)).2.1 (primitive (C.right i)).2.1 := by
  simp [primitive, C.distinct same i]

theorem mark_ne_primitive (same : C.AtGates) (i : Fin k) (p : Port n m) :
    C.newMark A i ≠ primitive p := by
  intro eq
  have he := congrArg (fun t : Test n m => t.2.1.card) eq
  simp [newMark,joinTest,primitive,C.distinct same i] at he

theorem mark_injective (same : C.AtGates) : Function.Injective (C.newMark A) := by
  intro i j eq
  have hv : (C.left i).1 = (C.left j).1 := congrArg (fun t : Test n m => t.1) eq
  have hm : (C.left i).2 ∈ (C.newMark A j).2.1 := by
    rw [← eq]
    simp [newMark,joinTest,primitive]
  simp [newMark,joinTest,primitive] at hm
  rcases hm with he | he
  · exact C.left_inj (Prod.ext hv he)
  exact (C.separate i j (Prod.ext (hv.trans (same j)) he)).elim

noncomputable def successor (k : ℕ) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective next (Finite.surjective_iff_bijective.mp (next_surjective k))

theorem reading_link (i : Fin k) :
    reading A (C.left (next i)) = reading A (W.rev (C.right i)) := by
  rw [C.wire]

/-- Every visit is a genuine real site. Its two inputs are the primitive
tests on the corresponding ports. -/
noncomputable def firstCircuit (same : C.AtGates) (one : C.Single A) :
    Circuit W ∅ k where
  left i := primitive (C.left i)
  right i := primitive (C.right i)
  refL i := reading A (C.left i)
  refR i := reading A (C.right i)
  next := successor k
  out i := {C.newMark A i}
  visits i := .site _ (same i) (C.site_disjoint same i)
  wires B agree i := by
    rw [read_primitive,read_primitive]
    change reading B (C.right i) = reading B (C.left (next i))
    rw [C.reading_link]
    simp only [reading, agree (C.right i)]
  unique := by
    obtain ⟨i,hi,rest⟩ := one
    refine ⟨i,?_,?_⟩
    · change reading A (C.right i) ≠ reading A (C.left (next i))
      rw [C.reading_link]
      unfold reading
      cases h : A (C.right i).1 (C.right i).2 <;>
        cases g : A (W.rev (C.right i)).1 (W.rev (C.right i)).2 <;> simp_all
    · intro j hj
      change reading A (C.right j) = reading A (C.left (next j))
      rw [C.reading_link]
      simp only [reading, rest j hj]
  separate := by
    intro i _ j _ hne
    simp [Function.onFun, (C.mark_injective A same).ne hne]

theorem first_row (same : C.AtGates) (one : C.Single A) :
    (C.firstCircuit A same one).row = C.markSet A := by
  ext t
  simp [Circuit.row,firstCircuit,markSet,eq_comm]

def allTests (n m : ℕ) : Row n m :=
  Finset.univ.image primitive

/-- After any subset of the merges all completed tests and all unused
singleton tests are available. -/
theorem merge_sites (same : C.AtGates) (I : Finset (Fin k)) :
    ∃ B, Edit (allTests n m) B ∧ (∀ i ∈ I, C.newMark A i ∈ B) ∧
      ∀ p, (∀ i ∈ I, p ≠ C.left i ∧ p ≠ C.right i) → primitive p ∈ B := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨_,.keep _,by simp,fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  | @insert i I hi ih =>
    obtain ⟨B,hB,marks,unused⟩ := ih
    have hl : primitive (C.left i) ∈ B :=
      unused _ fun j hj => ⟨C.left_inj.ne (fun e => hi (e.symm ▸ hj)),C.separate i j⟩
    have hr : primitive (C.right i) ∈ B :=
      unused _ fun j hj => ⟨(C.separate j i).symm,C.right_inj.ne (fun e => hi (e.symm ▸ hj))⟩
    refine ⟨_,.merge hB hl hr (primitive_injective.ne (C.separate i i)) (same i)
      (reading A (C.left i) + reading A (C.right i)),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨C.mark_ne_primitive A same _ _, Finset.mem_erase.mpr
            ⟨C.mark_ne_primitive A same _ _,marks j hj⟩⟩)
    · intro p hp
      obtain ⟨pl,pr⟩ := hp i (Finset.mem_insert_self _ _)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨primitive_injective.ne pr,
        Finset.mem_erase.mpr ⟨primitive_injective.ne pl,
          unused _ fun j hj => hp j (Finset.mem_insert_of_mem hj)⟩⟩)

theorem first_edit (same : C.AtGates) : Edit (allTests n m) (C.visible A) := by
  obtain ⟨B,hB,marks,unused⟩ := C.merge_sites A same Finset.univ
  apply Edit.drop hB
  intro t ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact marks i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
  exact unused p fun i _ => (Finset.mem_filter.mp hp).2 i

theorem first_history (same : C.AtGates) (one : C.Single A) :
    History W {C.markSet A} (C.visible A) := by
  have base : History W ∅ (allTests n m) := by
    apply History.start
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p.2,rfl,rfl⟩
  have live : (C.firstCircuit A same one).row ⊆ C.visible A := by
    rw [C.first_row]
    exact Finset.subset_union_left
  have h := History.step base (C.firstCircuit A same one) (C.first_edit A same) live
  rw [C.first_row] at h
  exact h

theorem first_valid (same : C.AtGates) (one : C.Single A) : IsRow W (C.markSet A) :=
  (C.first_history A same one).valid.1.2 _ (Finset.mem_singleton_self _)

theorem mark_zero (same : C.AtGates) (i : Fin k) : readTest A (C.newMark A i) = 0 := by
  unfold newMark
  rw [join_read (same i) (C.site_disjoint same i),read_primitive,read_primitive]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

theorem first_zero (same : C.AtGates) (t : Test n m) (ht : t ∈ C.markSet A) :
    readTest A t = 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact C.mark_zero A same i

variable {𝕂 : Type*} [Field 𝕂]

theorem first_score (same : C.AtGates) (v : Fin n) (X : Word m) :
    (rowScore (C.markSet A) v X : 𝕂) =
      ∑ i, if v = (C.left i).1 then test (C.newMark A i) X else 0 := by
  rw [rowScore,markSet,Finset.sum_image (C.mark_injective A same).injOn]
  rfl

/-- A new test is the parity of the changes of its two children. -/
theorem mark_result (same : C.AtGates) (i : Fin k) (X : Word m) :
    result (C.newMark A i) X =
      if xor (xor (A (C.left i).1 (C.left i).2) (X (C.left i).2))
        (xor (A (C.right i).1 (C.right i).2) (X (C.right i).2)) then 1 else 0 := by
  change readTest (fun _ => X) (C.newMark A i) = _
  unfold newMark
  rw [join_read (same i) (C.site_disjoint same i),read_primitive,read_primitive]
  exact (by decide : ∀ a b x y : Bool, ((if x then (1 : ZMod 2) else 0) +
    (if y then 1 else 0)) + ((if a then 1 else 0) + (if b then 1 else 0)) =
    if xor (xor a x) (xor b y) then 1 else 0)
    (A (C.left i).1 (C.left i).2) (A (C.right i).1 (C.right i).2)
    (X (C.left i).2) (X (C.right i).2)

theorem mark_test (same : C.AtGates) (i : Fin k) (X : Word m) :
    (test (C.newMark A i) X : 𝕂) =
      asScalar (xor (xor (A (C.left i).1 (C.left i).2) (X (C.left i).2))
        (xor (A (C.right i).1 (C.right i).2) (X (C.right i).2))) := by
  rw [test,C.mark_result A same]
  unfold asScalar
  split <;> simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one]

theorem first_score_xor (same : C.AtGates) (v : Fin n) (X : Word m) :
    (rowScore (C.markSet A) v X : 𝕂) =
      ∑ i, if v = (C.left i).1 then
        asScalar (xor (xor (A (C.left i).1 (C.left i).2) (X (C.left i).2))
          (xor (A (C.right i).1 (C.right i).2) (X (C.right i).2))) else 0 := by
  rw [C.first_score A same]
  simp only [C.mark_test A same]

theorem first_eval (same : C.AtGates) (Y : Assignment n m) :
    (eval Y (rowScore (C.markSet A)) : 𝕂) =
      ∑ i, asScalar (xor (xor (A (C.left i).1 (C.left i).2) (Y (C.left i).1 (C.left i).2))
        (xor (A (C.right i).1 (C.right i).2) (Y (C.right i).1 (C.right i).2))) := by
  rw [eval_row,markSet,Finset.sum_image (C.mark_injective A same).injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.mark_test A same]
  change asScalar (𝕂 := 𝕂) (xor (xor (A (C.left i).1 (C.left i).2)
    (Y (C.left i).1 (C.left i).2))
    (xor (A (C.right i).1 (C.right i).2) (Y (C.left i).1 (C.right i).2))) = _
  rw [same i]

theorem eval_reference_zero (same : C.AtGates) :
    (eval A (rowScore (C.markSet A)) : 𝕂) = 0 := by
  rw [eval_row]
  refine Finset.sum_eq_zero fun t ht => ?_
  have h := C.first_zero A same t ht
  unfold readTest at h
  simp [test,h]

end TriangleFree.CycleOdd.Trace

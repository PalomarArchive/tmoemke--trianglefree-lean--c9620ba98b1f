-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EntryLayout
public import TriangleFree.Continuation
public import TriangleFree.Funded

@[expose] public section

/-!
Place the first paid search in the layout with a single live center.
After expansion, projecting the maximizing lift back to this layout
preserves exactly the outstanding disagreements. Its center agrees
with the real words by selecting their unique mark.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G K : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)
    {π σ : Port n m → ℝ} {fee : ℝ} {Y : Assignment n m}

noncomputable def prices (σ : Port n m → ℝ) (fee : ℝ) : Port n m → ℝ :=
  fun p => B.C.firstPrice σ fee p.1 p.2

theorem price_eq (σ : Port n m → ℝ) (fee : ℝ) :
    shift B.score (B.prices σ fee) = B.adjusted σ fee := rfl

theorem live_price (paid : B.Paid σ fee) (p : Port n m) (mark : B.layout.marked p) :
    B.prices σ fee p = fee := by
  obtain ⟨i,rfl⟩ := (B.layout_mark p).mp mark
  simp [prices,CycleOdd.Trace.firstPrice,(paid.frozen i).1,B.C.left_inj.eq_iff]

theorem live_positive (paid : B.Paid σ fee) (p : Port n m) (mark : B.layout.marked p) :
    0 < B.prices σ fee p := by
  rw [B.live_price paid p mark]
  exact paid.pos

theorem positive_funds (paid : B.Paid σ fee) : Funded B.layout (B.prices σ fee) := by
  refine ⟨⟨σ,B.exterior_skew paid.skew paid.frozen,fun _ => fee,?_⟩,
    fun p h => (B.live_positive paid p h).le⟩
  intro p
  rw [show B.layout.groups = {Finset.univ.image B.C.left} from rfl,Finset.sum_singleton]
  by_cases h : p ∈ Finset.univ.image B.C.left
  · rw [ite_eq_left h]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rw [B.live_price paid _ ((B.layout_mark _).mpr ⟨i,rfl⟩),(paid.frozen i).1,zero_add]
  have no (i) : p ≠ B.C.left i := fun e => h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)
  simp [prices,CycleOdd.Trace.firstPrice,no,h]

theorem target_outside {p : Port n m} (target : p ∈ D) : B.outside p := by
  rw [← B.targets,otherFaults,Finset.mem_sdiff] at target
  have bad : ¬aligned W B.word p := (mem_faults _ _ _).mp target.1
  have last (j) (h : ¬aligned W B.word (B.C.right j)) :
      W.rev (B.C.right j) = B.C.left ⟨0,B.positive⟩ := by
    have e := (B.last j).mp h
    rw [B.C.wire]
    exact congrArg B.C.left (Fin.ext (by simp [CycleOdd.next,e]))
  intro i
  constructor
  · obtain ⟨j,rfl⟩ := CycleOdd.next_surjective B.k i
    rw [← B.C.wire]
    intro eq
    have e := last j (fun h => bad (eq.symm ▸ (aligned_mate _ _ _).mpr h))
    exact target.2 (Finset.mem_insert.mpr (.inl (eq.trans e)))
  intro eq
  have e := last i (eq ▸ bad)
  apply target.2
  apply Finset.mem_insert_of_mem
  exact Finset.mem_singleton.mpr (eq.trans ((W.inv _).symm.trans (congrArg W.rev e)))

theorem restart_faults (hy : B.Augmented K π fee Y) (p : Port n m) :
    let U := B.C.firstProject B.word B.same Y
    U p.1 p.2 ≠ U (B.layout.wire p).1 (B.layout.wire p).2 ↔ p ∈ faults W Y := by
  by_cases off : B.outside p
  · have eq : B.layout.wire p = W.rev p := ite_eq_left off
    dsimp only
    rw [eq,B.C.first_project_outside _ _ _ _ off,
      B.C.first_project_outside _ _ _ _ (B.outside_mate off),mem_faults]
  have eq : B.layout.wire p = p := ite_eq_right off
  have no : p ∉ faults W Y := fun h => off (B.target_outside (hy.subset h))
  simp [eq,no]

theorem restart_marks (hy : B.Augmented K π fee Y) :
    ∀ g ∈ B.layout.groups, ∃! p, p ∈ g ∧ B.C.firstProject B.word B.same Y p.1 p.2 = true := by
  intro g hg
  rw [Finset.mem_singleton.mp hg]
  obtain ⟨t,mem,one,rest⟩ := hy.one
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
  rw [B.C.first_read_project B.word B.same] at one
  refine ⟨B.C.left i,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩,?_⟩
  · split at one
    · assumption
    · exact (zero_ne_one one).elim
  rintro p ⟨hp,hp'⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  by_contra ne
  have zero := rest _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    ((B.C.mark_injective B.word B.same).ne (fun h => ne (congrArg B.C.left h)))
  rw [B.C.first_read_project B.word B.same,ite_eq_left hp'] at zero
  exact one_ne_zero zero

theorem restart (eq : priced K ∅ π 0 = G) (paid : B.Paid σ fee)
    (hy : B.Augmented K (π+σ) fee Y) (dis : ¬Agrees W Y) :
    ∃ U : Assignment n m,
      (∀ v, MaxWord (B.dom v) (shift B.score (B.prices σ fee) v) (U v)) ∧
      (∀ g ∈ B.layout.groups, ∃! p, p ∈ g ∧ U p.1 p.2 = true) ∧
      (∃ p : Port n m, U p.1 p.2 ≠ U (B.layout.wire p).1 (B.layout.wire p).2) := by
  refine ⟨B.C.firstProject B.word B.same Y,?_,B.restart_marks hy,?_⟩
  · have fiber := B.C.first_priced_fiber B.word B.same S K π σ fee paid.frozen
    rw [eq] at fiber
    exact fun v => ((fiber v).tight (hy.peak v)).1
  obtain ⟨p,hp⟩ := not_forall.mp dis
  exact ⟨p,(B.restart_faults hy p).mpr ((mem_faults W Y p).mpr hp)⟩

end TriangleFree.Search.FirstCycle

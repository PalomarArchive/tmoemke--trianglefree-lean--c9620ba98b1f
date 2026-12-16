-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Hit

@[expose] public section

/-! Flipping a shortest hit removes exactly the root and target disagreements.
Every gate remains tight, including gates visited many times. -/
namespace TriangleFree.Search
open Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {n m : ℕ}
    {W : Wires n m} {S : Domain n m} {F : Table n m 𝕂} {A : Assignment n m}
    {r : Port n m} {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}

def faults (W : Wires n m) (A : Assignment n m) : Finset (Port n m) :=
  Finset.univ.filter fun p => A p.1 p.2 ≠ A (W.rev p).1 (W.rev p).2

@[simp] theorem mem_faults (W : Wires n m) (A : Assignment n m) (x : Port n m) :
    x ∈ faults W A ↔ A x.1 x.2 ≠ A (W.rev x).1 (W.rev x).2 := by simp [faults]

theorem faults_empty : faults W A = ∅ ↔ Agrees W A := by
  simp [Finset.eq_empty_iff_forall_notMem,Agrees]

theorem reverse_fault {x : Port n m} : W.rev x ∈ faults W A ↔ x ∈ faults W A := by
  simp [W.inv x,ne_comm]

theorem move_faults {p t : Port n m} {T : Finset (Port n m)} {Y : Assignment n m}
    (hd : ∀ v, Changes (A v) (Y v) = slice T v)
    (hp : p ∈ T) (ht : t ∈ T) (bp : p ∈ faults W A) (bt : t ∈ faults W A)
    (sep : t ≠ p ∧ t ≠ W.rev p)
    (interior : ∀ x ∈ T, x ≠ p → x ≠ t → x ∉ faults W A ∧ W.rev x ∈ T) :
    faults W Y = faults W A \ {p,W.rev p,t,W.rev t} := by
  have changed (x : Port n m) : A x.1 x.2 ≠ Y x.1 x.2 ↔ x ∈ T := by
    rw [← mem_changes,hd,mem_slice]
  have flips (x : Port n m) (h : x ∈ T) : Y x.1 x.2 = !(A x.1 x.2) := by
    have d := (changed x).mpr h
    cases a : A x.1 x.2 <;> cases b : Y x.1 x.2 <;> simp_all only [Bool.not_true,
      Bool.not_false,ne_eq,not_true_eq_false]
  have same (x : Port n m) (h : x ∉ T) : Y x.1 x.2 = A x.1 x.2 :=
    (not_not.mp (mt (changed x).mp h)).symm
  have endpoint (x : Port n m) (b : x ∈ faults W A) (inT : x ∈ T) : x = p ∨ x = t := by
    by_contra! h
    exact (interior x inT h.1 h.2).1 b
  have moved (x : Port n m) (b : x ∈ faults W A) (inT : x ∈ T) : x ∉ faults W Y := by
    have outside : W.rev x ∉ T := by
      intro contra
      have ne : W.rev x ≠ x := by
        intro e
        exact (mem_faults _ _ _).mp b (by rw [e])
      have a := endpoint _ (reverse_fault.mpr b) contra
      rcases endpoint x b inT with rfl | rfl
      · exact sep.2 ((a.resolve_left ne).symm)
      · have rev := congrArg W.rev (a.resolve_right ne)
        rw [W.inv] at rev
        exact sep.2 rev
    rw [mem_faults,flips x inT,same _ outside,not_not]
    have ne := (mem_faults _ _ _).mp b
    cases h : A x.1 x.2 <;> cases j : A (W.rev x).1 (W.rev x).2 <;> simp_all
  ext x
  rw [Finset.mem_sdiff]
  have ends : x ∈ ({p,W.rev p,t,W.rev t} : Finset (Port n m)) ↔
      x = p ∨ x = W.rev p ∨ x = t ∨ x = W.rev t := by simp
  rw [ends]
  by_cases hx : x = p ∨ x = W.rev p ∨ x = t ∨ x = W.rev t
  · rw [iff_false_intro (not_not_intro hx),and_false,iff_false]
    rcases hx with rfl | rfl | rfl | rfl
    · exact moved _ bp hp
    · exact mt reverse_fault.mp (moved _ bp hp)
    · exact moved _ bt ht
    · exact mt reverse_fault.mp (moved _ bt ht)
  rw [and_iff_left hx]
  have e : x ∈ T ↔ W.rev x ∈ T := by
    push Not at hx
    refine ⟨fun h => (interior x h hx.1 hx.2.2.1).2,fun h => ?_⟩
    have hp' : W.rev x ≠ p := fun e => hx.2.1 ((W.inv x).symm.trans (congrArg W.rev e))
    have ht' : W.rev x ≠ t := fun e => hx.2.2.2 ((W.inv x).symm.trans (congrArg W.rev e))
    simpa only [W.inv x] using (interior _ h hp' ht').2
  rw [mem_faults,mem_faults]
  by_cases h : x ∈ T
  · simp [flips x h,flips _ (e.mp h)]
  · rw [same _ h,same _ (mt e.mpr h)]

theorem hit_augment (exchange : ∀ v, Exchange (S v) (F v))
    (top : ∀ v, MaxWord (S v) (F v) (A v)) (hit : (network W S F A r bad).Hit)
    (clear : ¬ (network W S F A r bad).Collision) :
    ∃ (Y : Assignment n m) (t : Port n m), (∀ v, MaxWord (S v) (F v) (Y v)) ∧
      t ∈ faults W A ∧ t ≠ r ∧ t ≠ W.rev r ∧
      faults W Y = faults W A \ {r,W.rev r,t,W.rev t} ∧ faults W Y ⊂ faults W A := by
  obtain ⟨p,t,k,T,root,w,short⟩ := hit.shortest
  have ord := w.ordered clear (.start root) short
  choose Y peak diff using fun v => (slice_ordered ord v).realize (exchange v) (top v)
  obtain ⟨hp,ht,target,inner⟩ := w.ends
  have bp : p ∈ faults W A := (mem_faults _ _ _).mpr root.bad
  have bt : t ∈ faults W A := (mem_faults _ _ _).mpr target.1
  have ne : t ≠ r ∧ t ≠ W.rev r :=
    ⟨fun e => target.2 (.inl e),fun e => target.2 (.inr e)⟩
  have pr : p = r ∨ p = W.rev r := root
  have sep : t ≠ p ∧ t ≠ W.rev p := by
    rcases pr with e | e
    · rwa [e]
    · rw [e,W.inv]
      exact ne.symm
  have eq := move_faults diff hp ht bp bt sep (fun x hx h1 h2 =>
    ⟨fun f => (mem_faults _ _ _).mp f (inner x hx h1 h2).1,(inner x hx h1 h2).2⟩)
  have reduced : faults W Y ⊂ faults W A := by
    rw [eq]
    exact ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h bp)).2 (by simp)⟩
  refine ⟨Y,t,peak,bt,ne.1,ne.2,?_,reduced⟩
  rcases pr with e | e
  · rwa [e] at eq
  · rw [eq,e,W.inv,Finset.insert_comm]

end TriangleFree.Search

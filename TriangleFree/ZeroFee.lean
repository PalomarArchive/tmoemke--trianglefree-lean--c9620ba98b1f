-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NoHit
public import TriangleFree.NoReturn
public import TriangleFree.FirstLift

@[expose] public section

/-! Any tight projected assignment with a selected mark and no new
exterior disagreements contradicts the choice of the original words.
Even if it selects several marks, we can keep one entire branch and
reset every other branch before expanding the cycle. -/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

def Fewest : Prop := ∀ Y, (∀ v, MaxWord (S v) (G v) (Y v)) →
    (faults W B.word).card ≤ (faults W Y).card

theorem root_bad : ¬aligned W B.word (B.C.left ⟨0,B.positive⟩) := by
  obtain ⟨j,hj⟩ := CycleOdd.next_surjective B.k ⟨0,B.positive⟩
  have eq := congrArg Fin.val hj
  have last : j.val + 1 = B.k := by
    unfold CycleOdd.next at eq
    split at eq <;> simp only at eq <;> omega
  rw [← hj,← B.C.wire,aligned_mate]
  exact (B.last j).mpr last

theorem count : (faults W B.word).card = D.card + 2 := by
  rw [count_other B.root_bad,B.targets]

abbrev branch (i : Fin B.k) := B.C.From (Link S G B.word) i

theorem branch_unique {i j : Fin B.k} {z : Port n m} (ha : B.branch i z)
    (hb : B.branch j z) : i = j :=
  B.C.branches_disjoint B.turns B.distinct B.start.link_generic ha hb

theorem isolate (i : Fin B.k) (U : Assignment n m)
    (hu : ∀ v, MaxWord (B.dom v) (B.score v) (U v)) :
    ∃ V : Assignment n m, (∀ v, MaxWord (B.dom v) (B.score v) (V v)) ∧
      (∀ z : Port n m, B.branch i z → V z.1 z.2 = U z.1 z.2) ∧
      ∀ z : Port n m, ¬B.branch i z → V z.1 z.2 = B.current z.1 z.2 := by
  classical
  let T (v : Fin n) := Finset.univ.filter (fun a : Fin m => B.branch i (v,a))
  have mem (v a) : a ∈ T v ↔ B.branch i (v,a) := by simp [T]
  have closed (v) : TurnClosed (B.dom v) (B.score v) (B.current v) (T v) := by
    intro a b t
    have old := B.C.first_no_merge B.word B.same B.start.exchange B.start.peak
      (fun j => (B.turns j).2) v (.rel a b t)
    have path := CycleOdd.Trace.component_link old
    rw [mem,mem]
    exact ⟨fun h => .inside h path, fun h => .inside h (.symm _ _ path)⟩
  refine ⟨fun v => splice (B.current v) (U v) (T v),
    fun v => max_splice (B.exchange _) (B.peak v) (hu v) (closed v),?_,?_⟩
  · intro z hz
    simp [splice,mem,hz]
  · intro z hz
    simp [splice,mem,hz]

theorem expand_one (i : Fin B.k) (U : Assignment n m)
    (hu : ∀ v, MaxWord (B.dom v) (B.score v) (U v))
    (mark : U (B.C.left i).1 (B.C.left i).2 = true)
    (rest : ∀ z, B.outside z → z ∈ faults W U → z ∈ D) :
    ∃ Y, (∀ v, MaxWord (S v) (G v) (Y v)) ∧ faults W Y ⊆ D := by
  obtain ⟨V,hv,onBranch,elsewhere⟩ := B.isolate i U hu
  have singleMark (j) : V (B.C.left j).1 (B.C.left j).2 = decide (j = i) := by
    by_cases h : j = i
    · subst j
      rw [onBranch _ .start,mark]
      simp
    rw [elsewhere _ (fun g => h (B.branch_unique .start g)),B.zero]
    simp [h]
  have same (j) (ne : j ≠ i) (z) (path : Relation.EqvGen (Link S G B.word) (B.C.left j) z)
      (off : B.outside z) : V z.1 z.2 = B.word z.1 z.2 := by
    rw [elsewhere z (fun g => ne (B.branch_unique (.inside .start path) g))]
    exact B.C.first_project_outside B.word B.same B.word z off
  have outside (z) (off : B.outside z) (hz : z ∈ faults W V) : z ∈ D := by
    rw [mem_faults] at hz
    by_cases branch : B.branch i z
    · rw [onBranch _ branch,onBranch _ (.wire branch off)] at hz
      exact rest z off ((mem_faults _ _ _).mpr hz)
    have rev : ¬ B.branch i (W.rev z) := by
      intro h
      exact branch (by simpa only [W.inv z] using h.wire (B.outside_mate off))
    rw [elsewhere _ branch,elsewhere _ rev] at hz
    exact (B.outside_faults z off).mp ((mem_faults _ _ _).mpr hz)
  obtain ⟨Y,maxY,le,_⟩ := B.C.first_lift_projected B.start.exchange B.start.peak B.turns
    B.distinct B.single i hv singleMark same D outside
  exact ⟨Y,maxY,le⟩

theorem all_zero (few : B.Fewest) (U : Assignment n m)
    (hu : ∀ v, MaxWord (B.dom v) (B.score v) (U v))
    (rest : ∀ z, B.outside z → z ∈ faults W U → z ∈ D) (i : Fin B.k) :
    U (B.C.left i).1 (B.C.left i).2 = false := by
  by_contra h
  obtain ⟨Y,hy,sub⟩ := B.expand_one i U hu (by simpa using h) rest
  have le := (few _ hy).trans (Finset.card_le_card sub)
  rw [B.count] at le
  omega

theorem no_hit (few : B.Fewest) (i : Fin B.k) : ¬ (B.net i).Hit := by
  intro hit
  obtain ⟨U,hu,h,rest⟩ := B.blocked i (B.no_return i) hit
  exact Bool.noConfusion (h.symm.trans (B.all_zero few U hu rest i))

end TriangleFree.Search.FirstCycle

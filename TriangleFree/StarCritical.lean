-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarSystem
public import TriangleFree.DoubleSupport
public import TriangleFree.PageReplace

@[expose] public section

/-! Any remaining obstruction has one supporting objective. Its optimal
set escapes the tight sets of every nonzero ordinary matching bound and
every nonzero support bound seen by the specified query budget. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m} {w y : Vec m}

def Settled (k : ℕ) (M : Word m) (a : Vec m) : Prop :=
  Ordinary.Unrestricted G M a ∨ G.Sparse k a ∨ G.Narrow k a

theorem settled_bound (hk : 3 ≤ k) (best : Best G.family w M)
    (easy : G.Settled k M w) (hy : G.cone M (G.system k M) y) : dot w y ≤ 0 := by
  rcases easy with opt|sparse|width
  · exact G.system_ordinary ((G.mem_family M).mp best.1) hk opt hy
  · exact Query.bound (D := G.starSpec (G.Screen M)) (by omega : 0 < k)
      (fun _ sound => G.sparse_law sound best sparse) hy.2
  · exact Query.bound (D := G.starSpec (G.Screen M)) (by omega : 0 < k)
      (fun P sound => G.narrow_bound width P sound best) hy.2

theorem strict_word (best : Best G.family w M) (ne : w ≠ 0) :
    ∃ Z ∈ G.family, dot w (diff M Z) < 0 := by
  by_contra! h
  have eq (Z) (hz : G.Feasible Z) : value w Z = value w M := by
    have le := h Z ((G.mem_family _).mpr hz)
    rw [dot_diff,sub_nonneg] at le
    exact le_antisymm (best.2 _ ((G.mem_family _).mpr hz)) le
  apply ne
  funext i
  have e := (eq _ (G.single_feasible i)).trans (eq _ G.empty_feasible).symm
  simpa [single, emptyWord,value,bit] using e

def localRows (k : ℕ) (M : Word m) (a : Vec m) : Prop :=
  G.rows M a ∨ (Best G.family a M ∧ a ≠ 0 ∧ G.Settled k M a)

theorem localRows_valid (hk : 3 ≤ k) (hy : G.cone M (G.system k M) y)
    (a : Vec m) (ha : G.localRows k M a) :
    dot a y ≤ 0 ∧ (∀ Z ∈ G.family, dot a (diff M Z) ≤ 0) ∧
      ∃ Z ∈ G.family, dot a (diff M Z) < 0 := by
  rcases ha with row|⟨best,ne,easy⟩
  · exact G.rows_valid hy.1 a row
  · refine ⟨G.settled_bound hk best easy hy,fun Z hz => ?_,G.strict_word best ne⟩
    rw [dot_diff]
    exact sub_nonpos.mpr (best.2 Z hz)

structure Critical (k : ℕ) (M : Word m) (w : Vec m) : Prop where
  best : Best G.family w M
  covered : G.Covered M w
  nonneg : ∀ i, 0 ≤ w i
  hard : ¬ G.Settled k M w
  escapes : ∀ a, Best G.family a M → a ≠ 0 → G.Settled k M a →
    ∃ Z ∈ ties G.family M w, value a Z < value a M

theorem critical_of_positive (best : Best G.family w M)
    (rich : Rich G.family M (G.localRows k M) w) (pos : 0 < dot w y) :
    G.Critical k M w := by
  have cov := G.covered_of_rich best (fun a h => rich a (.inl h))
  have escape (a : Vec m) (h : Best G.family a M) (ne : a ≠ 0) (easy : G.Settled k M a) :
      ∃ Z ∈ ties G.family M w, value a Z < value a M := by
    obtain ⟨Z,hz,lt⟩ := rich a (.inr ⟨h,ne,easy⟩)
    rw [dot_diff,sub_neg] at lt
    exact ⟨_,hz,lt⟩
  refine ⟨best,cov,G.nonnegative_of_covered best cov,fun easy => ?_,escape⟩
  have ne : w ≠ 0 := by rintro rfl; simp [dot] at pos
  obtain ⟨Z,hz,lt⟩ := escape w best ne easy
  exact lt.ne ((mem_ties _ _ _ _).mp hz).2

theorem Critical.pages {G : Graph n m} (h : G.Critical k M w) :
    ∃ T : Finset G.Page, T.Nonempty ∧
      (Forest.Model.mk (vacuous n) T w).Ready ∧
      (Forest.Model.mk (vacuous n) T w).opt 0 = value w M ∧
      ∀ X ∈ ties G.family M w, (Forest.Model.mk (vacuous n) T w).Valid 0 (X,()) := by
  obtain ⟨T,ready,eq,valid⟩ := Forest.Model.ready_graph h.best h.covered
  refine ⟨T,?_,ready,eq,valid⟩
  by_contra! empty
  apply h.hard
  left
  intro X hx
  let R := Forest.Model.mk (G := G) (vacuous n) T w
  have ok : R.Valid 0 (X,()) := by
    refine ⟨?_,?_⟩
    · simp [R,Avoids,empty]
    · simpa [Admits,vacuous,R] using hx
  have le := R.pay_le ok
  rw [show R.opt 0 = value w M from eq] at le
  simpa [R,Forest.Model.pay,vacuous] using le

theorem critical_bound (hm : G.Feasible M) (hk : 3 ≤ k)
    (test : ∀ w, G.Critical k M w → ∀ P : Law (Fin n) (Star m) k,
      Sound (G.starSpec (G.Screen M)) P →
      dot w (gain (G.starSpec (G.Screen M)) M P.mass) ≤ 0) :
    G.Conditions M (G.system k M) := by
  refine ⟨G.system_extends hm (by omega),fun w best _ _ y hy => ?_⟩
  refine supports_of_rich (G.localRows_valid hk hy) ?_ w best
  intro a ba rich
  by_contra! pos
  exact pos.not_ge (Query.bound (D := G.starSpec (G.Screen M)) (by omega : 0 < k)
    (test _ (G.critical_of_positive ba rich pos)) hy.2)

end TriangleFree.Graph

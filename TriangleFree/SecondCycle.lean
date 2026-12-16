-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Return
public import TriangleFree.Saturated
public import TriangleFree.Orbit

@[expose] public section

/-! A closed return has a support in which every wire contributes at
most two ports and every turn component contains at least two. The density
bound forces equality. The alternating orbit of the disagreement therefore
gives a genuine circuit, with distinct components even on repeated visits
to one gate. -/
namespace TriangleFree.Search

variable {P : Type*} [DecidableEq P] {mate : P → P} {ok : P → Prop}
    {R : P → P → Prop} {p t : P} {k : ℕ}

theorem Leg.support (inv : Function.Involutive mate) (same : ∀ x, ok (mate x) ↔ ok x)
    (sym : ∀ a b, R a b → R b a) (ne : ∀ a b, R a b → a ≠ b)
    (L : Leg mate ok R p t k) :
    ∃ T : Finset P, p ∈ T ∧ t ∈ T ∧
      (∀ x ∈ T, ∃ y ∈ T, x ≠ y ∧ R x y) ∧
      ∀ x ∈ T, x ≠ p → x ≠ t → ok x ∧ mate x ∈ T := by
  induction L with
  | @last a b e =>
    refine ⟨{a,b},by simp,by simp,?_,?_⟩
    · intro x h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨_,by simp,ne _ _ e,e⟩
      · exact ⟨_,by simp,(ne _ _ e).symm,sym _ _ e⟩
    intro x h ha hb
    simp [ha,hb] at h
  | @cons a b z l e good _ ih =>
    obtain ⟨U,first,last,pairs,inside⟩ := ih
    refine ⟨insert a (insert b U),by simp,by simp [last],?_,?_⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | m
      · exact ⟨_,by simp,ne _ _ e,e⟩
      · exact ⟨_,by simp,(ne _ _ e).symm,sym _ _ e⟩
      obtain ⟨y,hy,d,f⟩ := pairs x m
      exact ⟨y,by simp [hy],d,f⟩
    intro x hx ha hz
    simp only [Finset.mem_insert,ha,false_or] at hx
    rcases hx with rfl | m
    · exact ⟨good,by simp [first]⟩
    by_cases h : x = mate b
    · subst x
      exact ⟨(same _).mpr good,by simp [inv b]⟩
    obtain ⟨hx,hh⟩ := inside x m h hz
    exact ⟨hx,by simp [hh]⟩

/-- A trace rooted at a prescribed disagreement. The closing wire is
the only disagreement, and the turn components of the visits are distinct. -/
structure ClosedCycle (mate : P → P) (R : P → P → Prop) (b : P → Bool) (a : P) where
  k : ℕ
  positive : 0 < k
  C : CycleOdd.Trace mate k
  first : C.left ⟨0,positive⟩ = a
  turns : ∀ i, R (C.left i) (C.right i)
  distinct : ∀ i j, Relation.EqvGen R (C.left i) (C.left j) → i = j
  last : ∀ i, b (C.right i) ≠ b (mate (C.right i)) ↔ i.val + 1 = k

/-- A leg may visit a port repeatedly. Its support suffices to extract
the simple cycle through its two ends. -/
theorem closed_cycle [Fintype P] {b : P → Bool} {a : P}
    (inv : Function.Involutive mate)
    (sym : ∀ p q, R p q → R q p) (ne : ∀ p q, R p q → p ≠ q)
    (gen : Generic R (fun z => CycleOdd.sgn (b z)) mate)
    (bad : b a ≠ b (mate a))
    (leg : Leg mate (fun z => b z = b (mate z)) R a (mate a) k) :
    Nonempty (ClosedCycle mate R b a) := by
  have same (z) : b (mate z) = b (mate (mate z)) ↔ b z = b (mate z) := by
    rw [inv z,eq_comm]
  obtain ⟨T,ha,hb,pairs,mid⟩ := leg.support inv same sym ne
  have closed (x) (hx : x ∈ T) : mate x ∈ T := by
    by_cases e : x = a
    · rwa [e]
    by_cases f : x = mate a
    · rwa [f,inv]
    exact (mid _ hx e f).2
  have unitSign (z) : CycleOdd.sgn (b z) * CycleOdd.sgn (b z) = 1 := by
    cases b z <;> decide
  obtain ⟨free,uniq⟩ := two_ports gen unitSign inv closed pairs
  obtain ⟨j,C,⟨z,zero,first⟩,data,apart⟩ := trace_of_pairs ha inv closed free sym pairs uniq
  have pos : 0 < j := by omega
  have close (i : Fin j) : C.right i = mate a ↔ i.val + 1 = j := by
    rw [← inv.injective.eq_iff (a := C.right i),C.wire,inv,← first,C.left_inj.eq_iff]
    rw [Fin.ext_iff,zero]
    unfold CycleOdd.next
    by_cases h : i.val + 1 < j
    · simp [h, show i.val + 1 ≠ j by omega]
    · simp [show i.val + 1 = j by omega]
  refine ⟨j,pos,C,?_,fun i => (data i).2.2,apart,?_⟩
  · rw [show (⟨0,pos⟩ : Fin j) = z by exact Fin.ext zero.symm,first]
  intro i
  rw [← close]
  constructor
  · intro disagree
    by_contra no
    have other : C.right i ≠ a := fun e => C.separate z i (first.trans e.symm)
    exact disagree (mid _ (data i).2.1 other no).1
  · intro e
    rw [e,inv]
    exact bad.symm

end TriangleFree.Search

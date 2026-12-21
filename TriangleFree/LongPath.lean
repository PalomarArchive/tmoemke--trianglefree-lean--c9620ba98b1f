-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathCore

@[expose] public section

/-! On a square path with at least six vertices a triangle introducing
a new vertex must attach to one of the two end edges. -/
namespace TriangleFree.Graph.Visible

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {A : Finset α}
  {p : ℕ → α} {k : ℕ}

theorem Sq.flip (h : Sq R A p k) : Sq R A (fun i => p (k-1-i)) k := by
  constructor
  · intro i j hi hj e
    have := h.inj _ _ (by omega) (by omega) e
    omega
  · intro i j hi hj e
    unfold Near at e
    exact h.adj _ _ (by omega) (by omega) (by unfold Near; omega)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (h.cover hx)
    have := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨k-1-i,Finset.mem_range.mpr (by omega),
      by rw [show k-1-(k-1-i) = i by omega]⟩

theorem Sq.prepend (h : Sq R A p k) (sym : ∀ x y, R x y → R y x)
    (w : α) (out : ∀ i, i < k → p i ≠ w) (a : R (p 0) w) (b : R (p 1) w) :
    ∃ q, Sq R A q (k+1) := by
  refine ⟨fun i => if i = 0 then w else p (i-1), ?_, ?_, ?_⟩
  · intro i j hi hj e
    split at e <;> split at e
    · omega
    · exact (out _ (by omega) e.symm).elim
    · exact (out _ (by omega) e).elim
    · have := h.inj _ _ (by omega) (by omega) e
      omega
  · intro i j hi hj e
    unfold Near at e
    split <;> split
    · omega
    · rcases show j-1 = 0 ∨ j-1 = 1 by omega with fj|fj <;> rw [fj]
      · exact sym _ _ a
      · exact sym _ _ b
    · rcases show i-1 = 0 ∨ i-1 = 1 by omega with fi|fi <;> rw [fi]
      · exact a
      · exact b
    · exact h.adj _ _ (by omega) (by omega) (by unfold Near; omega)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (h.cover hx)
    exact Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr
      (Nat.succ_lt_succ (Finset.mem_range.mp hi)), by simp⟩

private theorem Sq.noFour (h : Sq R A p k) (small : Small R)
    {w : α} (out : ∀ i, i < k → p i ≠ w) {x : α} (hx : R x w)
    (a b c d : ℕ) (ab : a < b) (bc : b < c) (cd : c < d) (dk : d < k)
    (ea : R x (p a)) (eb : R x (p b)) (ec : R x (p c)) (ed : R x (p d)) : False := by
  let S : Finset ℕ := {a,b,c,d}
  have bd (i) (hi : i ∈ S) : i < k := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    omega
  have hw : w ∉ S.image p := by
    intro e
    obtain ⟨i,hi,hp⟩ := Finset.mem_image.mp e
    exact out i (bd i hi) hp
  have size := small x (insert w (S.image p)) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|e
    · exact hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp e
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption)
  rw [Finset.card_insert_of_notMem hw, Finset.card_image_of_injOn
    (fun i hi j hj => h.inj i j (bd i hi) (bd j hj))] at size
  have card : S.card = 4 := by
    simp [S,ab.ne,bc.ne,cd.ne, (ab.trans bc).ne,(bc.trans cd).ne, (ab.trans (bc.trans cd)).ne]
  omega

private theorem Sq.boundary (h : Sq R A p k) (small : Small R)
    {w : α} (out : ∀ i, i < k → p i ≠ w)
    {i : ℕ} (hi : i < k) (ei : R (p i) w) : i ≤ 1 ∨ k ≤ i+2 := by
  by_contra! hbad
  apply h.noFour small out ei (i-2) (i-1) (i+1) (i+2) <;> first | omega |
    exact h.adj _ _ hi (by omega) (by unfold Near; omega)

private theorem Sq.firstEdge (h : Sq R A p k) (small : Small R)
    {w : α} (out : ∀ i, i < k → p i ≠ w)
    {i j : ℕ} (hi : i ≤ 1) (far : i+2 < j) (hj : j < k)
    (ei : R (p i) w) (ij : R (p i) (p j)) : i = 0 := by
  by_contra hbad
  apply h.noFour small out ei 0 2 3 j <;> first | omega |
    exact h.adj _ _ (by omega) (by omega) (by unfold Near; omega)

private theorem Sq.commonEnd (h : Sq R A p k) (small : Small R)
    {w : α} (out : ∀ i, i < k → p i ≠ w)
    {l : ℕ} (long : 6 ≤ k) (hl : l < k-1)
    (ei : R (p 0) w) (ij : R (p 0) (p (k-1))) (il : R (p 0) (p l)) : l ≤ 2 := by
  by_contra hbad
  apply h.noFour small out ei 1 2 l (k-1) <;> first | omega |
    exact h.adj _ _ (by omega) (by omega) (by unfold Near; omega)

theorem Sq.longExtend (h : Sq R A p k) (sym : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬ R x x) (small : Small R) (long : 6 ≤ k)
    {i j l : ℕ} (hij : i < j) (hj : j < k) (hl : l < k)
    {w : α} (out : ∀ i, i < k → p i ≠ w)
    (e : R (p i) (p j)) (a : R (p i) (p l)) (b : R (p j) (p l))
    (wi : R (p i) w) (wj : R (p j) w) : ∃ q, Sq R A q (k+1) := by
  have bi := h.boundary small out (hij.trans hj) wi
  have bj := h.boundary small out hj wj
  have rev (r : ℕ) (hr : r < k) := out (k-1-r) (by omega)
  by_cases left : j ≤ 1
  · obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact h.prepend sym w out wi wj
  by_cases right : k ≤ i+2
  · apply h.flip.prepend sym w rev
    · rwa [show k-1-0 = j by omega]
    · rwa [show k-1-1 = i by omega]
  have zero := h.firstEdge small out (by omega : i ≤ 1) (by omega) hj wi e
  have last : k-1-j = 0 := by
    apply h.flip.firstEdge small rev (by omega : k-1-j ≤ 1) (by omega) (j := k-1-i) (by omega)
    · rwa [show k-1-(k-1-j) = j by omega]
    · rw [show k-1-(k-1-j) = j by omega, show k-1-(k-1-i) = i by omega]
      exact sym _ _ e
  have li : l ≠ i := fun f => irr _ (f ▸ a)
  have lj : l ≠ j := fun f => irr _ (f ▸ b)
  rw [zero] at e wi a
  rw [show j = k-1 by omega] at e wj b
  have l1 := h.commonEnd small out long (by omega) wi e a
  have l2 : k-1-l ≤ 2 := by
    apply h.flip.commonEnd small rev long (by omega)
    · simpa using wj
    · simpa using sym _ _ e
    · rwa [Nat.sub_zero,show k-1-(k-1-l) = l by omega]
  omega

end TriangleFree.Graph.Visible

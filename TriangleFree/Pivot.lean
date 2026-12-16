-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Link

@[expose] public section

/-! Switching one tight turn. When two cross turns are missing,
the four-switch theorem gives the simultaneous switch. -/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {n m : ℕ}
    {W : Wires n m} {S : Domain n m} {G : Table n m 𝕂} {A : Assignment n m}
    {p q x y : Port n m}

def Sw (A : Assignment n m) (p q : Port n m) : Assignment n m :=
  fun v => if v = p.1 then flip (A v) p.2 q.2 else A v

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_peak (top : ∀ v, MaxWord (S v) (G v) (A v)) (e : Link S G A p q) :
    ∀ v, MaxWord (S v) (G v) (Sw A p q v) := by
  intro v
  unfold Sw
  split
  · subst v; exact e.2.2
  · exact top v

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_pivot (e : Link S G A p q) (f : Link S G A p x) (h : x ≠ q) :
    Link S G (Sw A p q) x q := by
  refine ⟨f.1.symm.trans e.1, ?_⟩
  simp only [Sw, ← f.1, ↓reduceIte]
  exact turn_symm (pivot_turn e.2 f.2 (fun t => h (Prod.ext (f.1.symm.trans e.1) t.symm)))

private theorem turn_kept {U : Finset (Word m)} {F : Word m → 𝕂} {X : Word m}
    {a b i j : Fin m} (h : Exchange U F) (e : Turn U F X a b) (f : Turn U F X i j)
    (noai : ¬ Turn U F X a i) (noaj : ¬ Turn U F X a j) :
    Turn U F (flip X a b) i j := by
  have ia : i ≠ a := by rintro rfl; exact noaj f
  have ja : j ≠ a := by rintro rfl; exact noai (turn_symm f)
  have ib : i ≠ b := by rintro rfl; exact noai e
  have jb : j ≠ b := by rintro rfl; exact noaj e
  have eq : flip (flip X a b) i j = toggle X {i,j,a,b} := by
    funext k
    by_cases ki : k = i
    · subst k; simp [flip, toggle, ia, ib]
    by_cases kj : k = j
    · subst k; simp [flip, toggle, ja, jb]
    simp [flip, toggle, ki, kj]
  refine ⟨f.1, ?_⟩
  rw [eq]
  exact four_switch h f e ia ib ja jb (fun t => noai (turn_symm t))
    (fun t => noaj (turn_symm t))

theorem sw_preserve (h : ∀ v, Exchange (S v) (G v)) (e : Link S G A p q)
    (f : Link S G A x y) (hx : ¬ Link S G A p x) (hy : ¬ Link S G A p y) :
    Link S G (Sw A p q) x y := by
  refine ⟨f.1, ?_⟩
  by_cases eq : x.1 = p.1
  · have ff := f.2
    rw [eq] at ff
    simp only [Sw, eq, ↓reduceIte]
    exact turn_kept (h _) e.2 ff (fun t => hx ⟨eq.symm,t⟩) (fun t => hy ⟨eq.symm.trans f.1,t⟩)
  · simpa only [Sw, eq, ↓reduceIte] using f.2


theorem sw_first : Sw A p q p.1 p.2 = !(A p.1 p.2) := by
  simp [Sw, flip]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_second (e : Link S G A p q) : Sw A p q q.1 q.2 = !(A q.1 q.2) := by
  simp [Sw, flip, e.1]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_other (e : Link S G A p q) (hp : x ≠ p) (hq : x ≠ q) :
    Sw A p q x.1 x.2 = A x.1 x.2 := by
  by_cases eq : x.1 = p.1
  · have xp : x.2 ≠ p.2 := fun t => hp (Prod.ext eq t)
    have xq : x.2 ≠ q.2 := fun t => hq (Prod.ext (eq.trans e.1) t)
    simp [Sw, flip, eq, xp, xq]
  · simp [Sw, eq]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_bad (e : Link S G A p q)
    (bp : A p.1 p.2 ≠ A (W.rev p).1 (W.rev p).2)
    (bq : A q.1 q.2 = A (W.rev q).1 (W.rev q).2) (ne : W.rev q ≠ q) :
    Sw A p q q.1 q.2 ≠ Sw A p q (W.rev q).1 (W.rev q).2 := by
  have hp : W.rev q ≠ p := by
    intro eq
    subst p
    rw [W.inv q] at bp
    exact bp bq.symm
  rw [sw_second e, sw_other e hp ne, bq]
  simp

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_resolved (e : Link S G A p q)
    (bp : A p.1 p.2 ≠ A (W.rev p).1 (W.rev p).2)
    (bq : A q.1 q.2 = A (W.rev q).1 (W.rev q).2) :
    p ∉ faults W (Sw A p q) := by
  have hp : W.rev p ≠ p := fun h => bp (by rw [h])
  have hq : W.rev p ≠ q := by
    intro eq
    subst q
    rw [W.inv p] at bq
    exact bp bq.symm
  rw [mem_faults, sw_first, sw_other e hp hq, not_not]
  exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ bp

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_outside (e : Link S G A p q)
    (xp : x ≠ p) (xrp : x ≠ W.rev p) (xq : x ≠ q) (xrq : x ≠ W.rev q) :
    x ∈ faults W (Sw A p q) ↔ x ∈ faults W A := by
  have hp : W.rev x ≠ p := fun t => xrp ((W.inv x).symm.trans (congrArg W.rev t))
  have hq : W.rev x ≠ q := fun t => xrq ((W.inv x).symm.trans (congrArg W.rev t))
  rw [mem_faults, mem_faults, sw_other e xp xq, sw_other e hp hq]


omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_faults (e : Link S G A p q)
    (bp : A p.1 p.2 ≠ A (W.rev p).1 (W.rev p).2)
    (bq : A q.1 q.2 = A (W.rev q).1 (W.rev q).2) (ne : W.rev q ≠ q) :
    faults W (Sw A p q) = (faults W A \ {p,W.rev p}) ∪ {q,W.rev q} := by
  have hp := sw_resolved e bp bq
  have hp' : W.rev p ∉ faults W (Sw A p q) := mt reverse_fault.mp hp
  have hq : q ∈ faults W (Sw A p q) := (mem_faults _ _ _).mpr (sw_bad e bp bq ne)
  have hq' := reverse_fault.mpr hq
  ext x
  rw [Finset.mem_union, Finset.mem_sdiff]
  by_cases a : x ∈ ({q,W.rev q} : Finset _)
  · refine iff_of_true ?_ (.inr a)
    simp only [Finset.mem_insert, Finset.mem_singleton] at a
    rcases a with rfl | rfl
    · exact hq
    · exact hq'
  rw [or_iff_left a]
  by_cases b : x ∈ ({p,W.rev p} : Finset _)
  · refine iff_of_false ?_ (fun h => h.2 b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at b
    rcases b with rfl | rfl
    · exact hp
    · exact hp'
  rw [and_iff_left b]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at a b
  exact sw_outside e b.1 b.2 a.1 a.2

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem sw_free_decrease (e : Link S G A p q)
    (bp : A p.1 p.2 ≠ A (W.rev p).1 (W.rev p).2)
    (bq : A q.1 q.2 = A (W.rev q).1 (W.rev q).2) (fixed : W.rev q = q) :
    faults W (Sw A p q) ⊂ faults W A := by
  have hp := sw_resolved e bp bq
  have hp' : W.rev p ∉ faults W (Sw A p q) := mt reverse_fault.mp hp
  have hq : q ∉ faults W (Sw A p q) := by simp [fixed]
  refine ⟨?_,fun h => hp (h ((mem_faults _ _ _).mpr bp))⟩
  intro x hx
  have xp : x ≠ p := fun t => hp (t ▸ hx)
  have xrp : x ≠ W.rev p := fun t => hp' (t ▸ hx)
  have xq : x ≠ q := fun t => hq (t ▸ hx)
  exact (sw_outside e xp xrp xq (by rw [fixed]; exact xq)).mp hx

end TriangleFree.Search

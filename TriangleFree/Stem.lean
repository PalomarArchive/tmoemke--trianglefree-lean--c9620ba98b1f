-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Contact
public import TriangleFree.Peel

@[expose] public section

/-!
A return to one fresh mark may have a common stem. Moving the root
along the first turn of a shortest such return either resolves it or
leaves a shorter walk. In the latter case the return must now end at
the opposite occurrence. The selected mark and all allowed exterior
targets are tracked throughout.
-/

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)
    {i : Fin B.k} {X : Assignment n m} {p q : Port n m} {l : ℕ}

private abbrev usable (X : Assignment n m) (p : Port n m) :=
  B.outside p ∧ aligned W X p

/-- Count the root as already switched when it is on a mark. This
covers the initial return and all returns rooted on exterior wires. -/
private def markedAt (i : Fin B.k) (X : Assignment n m) (p : Port n m) : Prop :=
  ∀ j, (if B.C.left j = p then !(X (B.C.left j).1 (B.C.left j).2)
        else X (B.C.left j).1 (B.C.left j).2) = decide (j = i)

private def stemLoop (i : Fin B.k) (l : ℕ) : Prop :=
  ∃ (X : Assignment n m) (p : Port n m),
    (∀ v, MaxWord (B.dom v) (H v) (X v)) ∧ ¬ B.usable X p ∧ B.markedAt i X p ∧
    (∀ z, B.outside z → z ∈ otherFaults W X p → z ∈ D) ∧
    Leg W.rev (B.usable X) (Link B.dom H X) p p l

private theorem usable_mate {z : Port n m} (good : B.usable X z) :
    B.usable X (W.rev z) :=
  ⟨B.outside_mate good.1,(aligned_mate W X z).mpr good.2⟩

private theorem stem_marks (e : Link B.dom H X p q) (mark : B.markedAt i X p)
    (out : B.outside q) (j : Fin B.k) :
    Sw X p q (B.C.left j).1 (B.C.left j).2 = decide (j = i) := by
  rw [← mark j]
  by_cases eq : B.C.left j = p
  · rw [eq,ite_eq_left rfl,sw_first]
  rw [ite_eq_right eq]
  exact sw_other e eq (out j).1.symm

private theorem stem_preserve (e : Link B.dom H X p q) (bad : ¬ B.usable X p)
    (z : Port n m) (good : B.usable X z) (nq : z ≠ q) (nm : z ≠ W.rev q) :
    B.usable (Sw X p q) z := by
  have np : z ≠ p := fun eq => bad (eq ▸ good)
  have mp : W.rev z ≠ p := fun eq => bad (eq ▸ B.usable_mate good)
  have mq : W.rev z ≠ q := fun eq => nm ((W.inv z).symm.trans (congrArg W.rev eq))
  refine ⟨good.1,?_⟩
  rw [aligned,sw_other e np nq,sw_other e mp mq]
  exact good.2

private theorem stem_targets (e : Link B.dom H X p q) (bad : ¬ B.usable X p)
    (good : B.usable X q) (targets : ∀ z, B.outside z → z ∈ otherFaults W X p → z ∈ D)
    (z : Port n m) (off : B.outside z) (nq : z ≠ q) (nm : z ≠ W.rev q)
    (hz : z ∈ faults W (Sw X p q)) : z ∈ D := by
  have fixed (out : B.outside p) : p ∉ faults W (Sw X p q) :=
    sw_resolved e (fun ok => bad ⟨out,ok⟩) good.2
  have np : z ≠ p := by
    rintro rfl
    exact fixed off hz
  have mp : z ≠ W.rev p := by
    intro eq
    have out := B.outside_mate off
    rw [eq,W.inv] at out
    rw [eq,reverse_fault] at hz
    exact fixed out hz
  exact targets z off (Finset.mem_sdiff.mpr
    ⟨(sw_outside e np mp nq nm).mp hz,by simp [np,mp]⟩)

private theorem stem_next (e : Link B.dom H X p q) (bad : ¬ B.usable X p)
    (good : B.usable X q) (free : W.rev q ≠ q) :
    ¬aligned W (Sw X p q) (W.rev q) := by
  have np : W.rev q ≠ p := fun eq => bad (eq ▸ B.usable_mate good)
  rw [aligned_mate,aligned,sw_second e,sw_other e np free]
  have ok := good.2
  unfold aligned at ok
  rw [ok]
  simp

/-- Removing the stem preserves the identity of the chosen mark. If the
switch reaches a free port, there is no new exterior fault. Otherwise
the remaining return has opposite ends on a single exterior wire. -/
theorem same_mark_at (ex : ∀ v, Exchange (B.dom v) (H v))
    (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (leg : Leg W.rev (fun z => B.outside z ∧ aligned W B.current z)
      (Link B.dom H B.current) (B.C.left i) (B.C.left i) l) :
    ∃ U : Assignment n m, (∀ v, MaxWord (B.dom v) (H v) (U v)) ∧
      (∀ j, U (B.C.left j).1 (B.C.left j).2 = decide (j = i)) ∧
      ((∀ z, B.outside z → z ∈ faults W U → z ∈ D) ∨
      ∃ (a : Port n m) (k : ℕ), B.outside a ∧ ¬aligned W U a ∧
        (∀ z, B.outside z → z ∈ otherFaults W U a → z ∈ D) ∧
        Leg W.rev (fun z => B.outside z ∧ aligned W U z) (Link B.dom H U) a (W.rev a) k) := by
  classical
  have loops : ∃ k, B.stemLoop H i k := by
    refine ⟨l,B.current,B.C.left i,top,fun h => (h.1 i).1 rfl,?_,?_,leg⟩
    · intro j
      simp only [B.zero, B.C.left_inj.eq_iff]
      by_cases eq : j = i <;> simp [eq]
    · intro z off hz
      exact (B.outside_faults z off).mp (Finset.mem_sdiff.mp hz).1
  have least (k : ℕ) (w : B.stemLoop H i k) : Nat.find loops ≤ k :=
    Nat.find_min' loops w
  have found := Nat.find_spec loops
  generalize Nat.find loops = d at found least
  obtain ⟨X,p,peak,bad,mark,targets,w⟩ := found
  cases w with
  | last e => exact (e.ne rfl).elim
  | @cons _ q _ r e good tail =>
    have new := sw_peak peak e
    have marks := B.stem_marks H e mark good.1
    have kept := B.stem_targets H e bad good targets
    refine ⟨_,new,marks,?_⟩
    by_cases fix : W.rev q = q
    · left
      intro z off hz
      have ne : z ≠ q := by
        rintro rfl
        exact (mem_faults _ _ _).mp hz (by rw [fix])
      exact kept z off ne (by rwa [fix]) hz
    have other (z) (off : B.outside z)
        (hz : z ∈ otherFaults W (Sw X p q) (W.rev q)) : z ∈ D := by
      rw [otherFaults_mate, otherFaults, Finset.mem_sdiff] at hz
      have ne := hz.2
      simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at ne
      exact kept z off ne.1 ne.2 hz.1
    have next := B.stem_next H e bad good fix
    have outside := B.outside_mate good.1
    have short (k) (u : Leg W.rev (B.usable X) (Link B.dom H X) p p k) : r + 1 ≤ k :=
      least k ⟨X,p,peak,bad,mark,targets,u⟩
    obtain ⟨k,t,le,last,walk⟩ := (Leg.shorten (R' := Link B.dom H (Sw X p q))
      W.inv (fun _ _ f => f.symm) e (fun _ _ => sw_preserve ex e)
      (fun _ => sw_pivot e) (B.stem_preserve H e bad) tail (show 0 < 1 by omega)
      (fun _ _ f => .cons e good f) short).resolve_left fix
    rcases last with eq | eq
    · right
      refine ⟨W.rev q,k,outside,next,other,?_⟩
      rw [W.inv]
      exact eq ▸ walk
    have again : B.markedAt i (Sw X p q) (W.rev q) := by
      intro j
      rw [ite_eq_right (outside j).1.symm]
      exact marks j
    have lower := least k ⟨_,W.rev q,new,fun h => next h.2,again,other,eq ▸ walk⟩
    omega

/-- A return to a single mark yields a maximizing assignment with
exactly one mark, together with a resolution or an exterior return. -/
theorem same_mark (ex : ∀ v, Exchange (B.dom v) (H v))
    (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (leg : Leg W.rev (fun z => B.outside z ∧ aligned W B.current z)
      (Link B.dom H B.current) (B.C.left i) (B.C.left i) l) :
    ∃ U : Assignment n m, (∀ v, MaxWord (B.dom v) (H v) (U v)) ∧
      (∃! j, U (B.C.left j).1 (B.C.left j).2 = true) ∧
      ((∀ z, B.outside z → z ∈ faults W U → z ∈ D) ∨
      ∃ (a : Port n m) (k : ℕ), B.outside a ∧ ¬aligned W U a ∧
        (∀ z, B.outside z → z ∈ otherFaults W U a → z ∈ D) ∧
        Leg W.rev (fun z => B.outside z ∧ aligned W U z) (Link B.dom H U) a (W.rev a) k) := by
  obtain ⟨U,hu,marks,done⟩ := B.same_mark_at H ex top leg
  exact ⟨U,hu,⟨i,by simp [marks],fun j hj => by simpa [marks] using hj⟩,done⟩

end TriangleFree.Search.FirstCycle

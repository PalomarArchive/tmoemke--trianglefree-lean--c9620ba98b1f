-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Turns
public import TriangleFree.DualRows

@[expose] public section

/-!
Switching on a hit. A walk can visit the same turn component twice
when it goes around a cycle before leaving. Two missing turns force
the simultaneous four-bit switch there. The product theorem handles
visits in different components of the same gate.
-/
namespace TriangleFree.Search
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂} {X : Word m}
  {e i j t : Fin m} {A : Finset (Fin m)}

def toggle (X : Word m) (A : Finset (Fin m)) : Word m :=
  fun k => if k ∈ A then !(X k) else X k

theorem toggle_pair (X : Word m) (e i : Fin m) : toggle X {e,i} = flip X e i := by
  funext k
  simp [toggle, flip]

private theorem reverse_pair (X : Word m) (e i : Fin m) : flip X i e = flip X e i := by
  funext k
  simp [flip, or_comm]

theorem shared_flip (X : Word m) (hei : e ≠ i) (hej : e ≠ j) (hij : i ≠ j) :
    flip (flip X e i) e j = flip X i j := by
  funext k
  by_cases hk : k = e
  · subst k; simp [flip,hei,hej]
  by_cases hi : k = i
  · subst k; simp [flip,hei.symm,hij]
  simp [flip,hk,hi]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
/-- The preliminary switch when the walk reaches a fully traversable cycle. -/
theorem pivot_turn (a : Turn S F X e i) (b : Turn S F X e j) (hij : i ≠ j) :
    Turn S F (flip X e i) i j := by
  refine ⟨hij,?_⟩
  rw [reverse_pair X i e, shared_flip X a.1.symm hij b.1]
  exact b.2

private theorem disjoint_flip (X : Word m) (hej : e ≠ j) (het : e ≠ t)
    (hij : i ≠ j) (hit : i ≠ t) :
    flip (flip X j t) e i = toggle X {e,i,j,t} := by
  funext k
  by_cases he : k = e
  · subst k; simp [flip,toggle,hej,het]
  by_cases hi : k = i
  · subst k; simp [flip,toggle,hij,hit]
  simp [flip,toggle,he,hi]

/-- Exchange at e on the two singly switched maximizers forces i as
partner. The hypotheses do not assume that both switches can coexist. -/
theorem four_switch (h : Exchange S F) (a : Turn S F X e i) (b : Turn S F X j t)
    (hej : e ≠ j) (het : e ≠ t) (hij : i ≠ j) (hit : i ≠ t)
    (noej : ¬ Turn S F X e j) (noij : ¬ Turn S F X i j) :
    MaxWord S F (toggle X {e,i,j,t}) := by
  have he : flip X e i e ≠ flip X j t e := by simp [flip,hej,het]
  obtain ⟨k,hk,ha,hb⟩ := tight_exchange h a.2 b.2 he
  have hki : k = i := by
    by_contra hn
    by_cases hj : k = j
    · subst k
      apply noij
      refine ⟨hij,?_⟩
      rw [← shared_flip X a.1 hej hij]
      exact ha.2
    by_cases ht : k = t
    · subst k
      apply noej
      have hb' := hb.2
      rw [reverse_pair X t j, reverse_pair _ t e,
        shared_flip X b.1.symm het.symm hej.symm, reverse_pair X e j] at hb'
      exact ⟨hej,hb'⟩
    simp [flip,ha.1.symm,hn,hj,ht] at hk
  subst k
  rw [← disjoint_flip X hej het hij hit]
  exact hb.2

/-- The combinatorial possibilities for the arguments touched in one
turn component, with no simultaneous optimality assumption. -/
inductive Visit (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) :
    Finset (Fin m) → Prop
  | none : Visit S F X ∅
  | once {e i : Fin m} : Turn S F X e i → Visit S F X {e,i}
  | twice {e i j t : Fin m} : Turn S F X e i → Turn S F X j t →
      e ≠ j → e ≠ t → i ≠ j → i ≠ t →
      ¬ Turn S F X e j → ¬ Turn S F X i j → Visit S F X {e,i,j,t}

theorem Visit.tight (h : Exchange S F) (hx : MaxWord S F X) (v : Visit S F X A) :
    MaxWord S F (toggle X A) := by
  cases v with
  | none => rwa [show toggle X ∅ = X by funext k; simp [toggle]]
  | once a => rw [toggle_pair]; exact a.2
  | twice a b ej et ij it noej noij => exact four_switch h a b ej et ij it noej noij

/-- All visits to this gate may now be realized in the same word. -/
theorem hit_tight (h : Exchange S F) (hx : MaxWord S F X)
    (visits : ∀ u, Visit S F X (A ∩ turnBlock S F X u)) :
    MaxWord S F (toggle X A) := by
  apply (max_components h hx _).mpr
  intro u
  refine ⟨_,(visits u).tight h hx,?_⟩
  intro k hk
  simp [toggle,hk]

end TriangleFree.Search

namespace TriangleFree
open Search
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂} {X : Word m}
  {T : Finset (Fin m)}

/-- A sequence of disjoint turns. The first end of each turn has no
turn to either end of any later one. All turns are tested at X. -/
inductive OrderedTurns (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) :
    Finset (Fin m) → Prop
  | nil : OrderedTurns S F X ∅
  | cons {T : Finset (Fin m)} (a b : Fin m) (ha : a ∉ T) (hb : b ∉ T)
      (turn : Turn S F X a b) (no : ∀ i ∈ T, ¬ Turn S F X a i)
      (tail : OrderedTurns S F X T) : OrderedTurns S F X (insert a (insert b T))

/-- Exchange at b between the singly flipped word and the whole suffix.
Any partner in the suffix would give a forbidden turn from a. -/
theorem OrderedTurns.tight (h : Exchange S F) (hx : MaxWord S F X)
    (seq : OrderedTurns S F X T) : MaxWord S F (toggle X T) := by
  induction seq with
  | nil => rwa [show toggle X ∅ = X by funext k; simp [toggle]]
  | @cons T a b ha hb turn no _ ih =>
    have pivot := turn_symm turn
    have ne : flip X b a b ≠ toggle X T b := by simp [flip,toggle,hb]
    obtain ⟨i,hi,hu,hv⟩ := tight_exchange h pivot.2 ih ne
    have ia : i = a := by
      by_contra hn
      have hin : i ∈ T := by
        by_contra hout
        simp [flip,toggle,hu.1.symm,hn,hout] at hi
      apply no i hin
      refine ⟨Ne.symm hn,?_⟩
      rw [← shared_flip X pivot.1 hu.1 (Ne.symm hn)]
      exact hu.2
    subst i
    have eq : flip (toggle X T) b a = toggle X (insert a (insert b T)) := by
      funext k
      by_cases hka : k = a
      · subst k; simp [flip,toggle,ha]
      by_cases hkb : k = b
      · subst k; simp [flip,toggle,hb]
      simp [flip,toggle,hka,hkb]
    rw [← eq]
    exact hv.2

theorem OrderedTurns.realize (h : Exchange S F) (hx : MaxWord S F X)
    (seq : OrderedTurns S F X T) : ∃ Y, MaxWord S F Y ∧ Changes X Y = T := by
  refine ⟨_,seq.tight h hx,?_⟩
  ext i
  by_cases hi : i ∈ T <;> simp [toggle,hi]

end TriangleFree

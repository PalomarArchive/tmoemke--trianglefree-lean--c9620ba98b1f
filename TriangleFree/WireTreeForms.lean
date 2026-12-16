-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeCredit

@[expose] public section

/-! Linearity on binary words is tested against singleton evaluations.
We use it below for the book formulas, including the chord counts. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {X : Word m}

def WordLinear (F : Word m → ℚ) : Prop :=
  ∀ X, value (fun j => F (Graph.single j)) X = F X

namespace WordLinear
variable {F H : Word m → ℚ} {α : Type}

theorem bitAt (e : Fin m) : WordLinear (fun X => bit (X e)) := by
  intro X
  rw [value,sum_eq_single_of_mem e (mem_univ _)]
  · simp [bit,Graph.single]
  intro j _ ne
  simp [bit,Graph.single,Ne.symm ne]

theorem add (h : WordLinear F) (k : WordLinear H) :
    WordLinear (fun X => F X + H X) := by
  intro X
  simp only [value,add_mul,sum_add_distrib]
  exact congrArg₂ (· + ·) (h X) (k X)

theorem sub (h : WordLinear F) (k : WordLinear H) :
    WordLinear (fun X => F X - H X) := by
  intro X
  simp only [value,sub_mul,sum_sub_distrib]
  exact congrArg₂ (· - ·) (h X) (k X)

theorem scale (q : ℚ) (h : WordLinear F) :
    WordLinear (fun X => q * F X) := by
  intro X
  simp only [value,mul_assoc,← mul_sum]
  exact congrArg (q * ·) (h X)

theorem total (s : Finset α) (f : α → Word m → ℚ) (h : ∀ i, WordLinear (f i)) :
    WordLinear (fun X => ∑ i ∈ s, f i X) := by
  intro X
  simp only [value,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => h i X

theorem masked (s : Word m → Finset α) (tag : α → Fin m) (q : α → ℚ)
    (sel : ∀ X i, i ∈ s X ↔ i ∈ s (fun _ => true) ∧ X (tag i) = true) :
    WordLinear (fun X => ∑ i ∈ s X, q i) := by
  have eq : (fun X => ∑ i ∈ s X, q i) =
      fun X => ∑ i ∈ s (fun _ => true), q i * bit (X (tag i)) := by
    funext X
    have sub : s X = (s (fun _ => true)).filter (fun i => X (tag i) = true) := by
      ext i
      rw [mem_filter]
      exact sel X i
    rw [sub,sum_filter]
    exact sum_congr rfl fun i _ => by cases X (tag i) <;> simp [bit]
  rw [eq]
  exact total _ (fun i X => q i * bit (X (tag i))) fun i => scale _ (bitAt _)

end WordLinear

omit [Fintype β] in
theorem fan_mask (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (u : Fin n)
    (X : Word m) (K : G.Page) :
    K ∈ P.fan T X e u ↔ K ∈ P.fan T (fun _ => true) e u ∧ X (spokeId e u K) = true := by
  constructor
  · intro h
    obtain ⟨k,w,out,v,f,g,F,on⟩ := mem_fan.mp h
    exact ⟨mem_fan.mpr ⟨k,w,out,v,f,g,F,rfl⟩,by rwa [F.spoke_id]⟩
  rintro ⟨h,on⟩
  obtain ⟨k,w,out,v,f,g,F,_⟩ := mem_fan.mp h
  exact mem_fan.mpr ⟨k,w,out,v,f,g,F,by rwa [← F.spoke_id]⟩

theorem chords_mask (P : Model G β) (l : P.Laws) (T : Finset (Fin n))
    (X : Word m) (K : G.Page) :
    K ∈ P.chords T X ↔ K ∈ P.chords T (fun _ => true) ∧ X (P.chordOf T K) = true := by
  constructor
  · intro h
    obtain ⟨k,w,u,v,e,f,g,F,hf,hg,_⟩ := mem_chords.mp h
    exact ⟨mem_chords.mpr ⟨k,w,u,v,e,f,g,F,hf,hg,rfl⟩,(P.chordOf_spec l h).2⟩
  rintro ⟨h,on⟩
  obtain ⟨w,u,v,f,g,F,hf,hg⟩ := (P.chordOf_spec l h).1
  exact mem_chords.mpr ⟨(mem_chords.mp h).1,w,u,v,_,f,g,F,hf,hg,on⟩

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.QueryRows

@[expose] public section

/-! A homogeneous system projecting onto a finite Minkowski sum.
Each summand receives its own block for its output and its auxiliary
variables. Two rows per output coordinate identify the sum, including
the empty sum when the index type is empty. -/
namespace TriangleFree.Lift
open Finset
noncomputable section

namespace Bundle
open Query
variable {ι : Type} [Fintype ι] {m d r : ℕ}

abbrev Row (ι : Type) (m r : ℕ) := ι × Fin r ⊕ Fin m ⊕ Fin m

def row (ι : Type) [Fintype ι] (m r : ℕ) :
    Row ι m r ≃ Fin (Fintype.card ι * r + (m+m)) :=
  Fintype.equivFinOfCardEq (by simp [Row])

def col (ι : Type) [Fintype ι] (m d : ℕ) :
    (ι × (Fin m ⊕ Fin d)) ≃ Fin (Fintype.card ι * (m+d)) :=
  Fintype.equivFinOfCardEq (by simp)

def first (i : ι) (e : Fin m) : Fin (Fintype.card ι * (m+d)) :=
  col ι m d (i,.inl e)

def second (i : ι) (e : Fin d) : Fin (Fintype.card ι * (m+d)) :=
  col ι m d (i,.inr e)

def place {k h : ℕ} (f : Fin k → Fin h) (w : Vec k) : Vec h :=
  ∑ e, w e • δ (f e)

theorem dot_place {k h : ℕ} (f : Fin k → Fin h) (w : Vec k) (z : Vec h) :
    dot (place f w) z = dot w (z ∘ f) := by
  rw [place,dot_sum]
  simp only [dot_scale,dot_δ]
  rfl

theorem dot_add {h : ℕ} (a b z : Vec h) :
    dot (a+b) z = dot a z + dot b z := by
  simp [dot,add_mul,sum_add_distrib]

def edge : Row ι m r → Vec m
  | .inl _ => 0
  | .inr (.inl e) => δ e
  | .inr (.inr e) => -δ e

def aux (L : ι → Lift m d r) : Row ι m r → Vec (Fintype.card ι * (m+d))
  | .inl (i,j) => place (first (d := d) i) ((L i).edgeRow j) +
      place (second (m := m) i) ((L i).auxRow j)
  | .inr (.inl e) => -(∑ i : ι, δ (first (d := d) i e))
  | .inr (.inr e) => ∑ i : ι, δ (first (d := d) i e)

def pack (x : ι → Vec m) (z : ι → Vec d) : Vec (Fintype.card ι * (m+d)) :=
  fun a =>
    let p := (col ι m d).symm a
    Sum.elim (x p.1) (z p.1) p.2

theorem pack_first (x : ι → Vec m) (z : ι → Vec d) (i : ι) :
    pack x z ∘ first (d := d) i = x i := by
  funext e
  simp [pack,first]

theorem pack_second (x : ι → Vec m) (z : ι → Vec d) (i : ι) :
    pack x z ∘ second (m := m) i = z i := by
  funext e
  simp [pack,second]

end Bundle

variable {ι : Type} [Fintype ι] {m d r : ℕ}

def bundle (L : ι → Lift m d r) :
    Lift m (Fintype.card ι * (m+d)) (Fintype.card ι * r + (m+m)) where
  edgeRow := Bundle.edge ∘ (Bundle.row ι m r).symm
  auxRow := Bundle.aux L ∘ (Bundle.row ι m r).symm

open Bundle

theorem bundle_holds (L : ι → Lift m d r) (y : Vec m)
    (z : Vec (Fintype.card ι * (m+d))) :
    (bundle L).Holds y z ↔
      (∀ i, (L i).Holds (z ∘ first (d := d) i) (z ∘ second (m := m) i)) ∧
      y = ∑ i : ι, z ∘ first (d := d) i := by
  have rows : (bundle L).Holds y z ↔
      ∀ a : Row ι m r, dot (edge a) y + dot (aux L a) z ≤ 0 := by
    constructor
    · intro h a
      simpa only [bundle,Function.comp_apply,Equiv.symm_apply_apply] using h (row ι m r a)
    · exact fun h i => h _
  rw [rows]
  constructor
  · intro h
    constructor
    · intro i j
      simpa only [edge,aux,Query.dot_zero,zero_add,dot_add,dot_place] using h (.inl (i,j))
    · funext e
      rw [Finset.sum_apply]
      apply le_antisymm
      · simpa only [edge,aux,Query.dot_δ,Query.dot_neg,Query.dot_sum,
          Function.comp_apply,← sub_eq_add_neg,sub_nonpos] using h (.inr (.inl e))
      · simpa only [edge,aux,Query.dot_δ,Query.dot_neg,Query.dot_sum,
          Function.comp_apply,neg_add_eq_sub,sub_nonpos] using h (.inr (.inr e))
  · rintro ⟨h,rfl⟩ (⟨i,j⟩|e|e)
    · simpa only [edge,aux,Query.dot_zero,zero_add,dot_add,dot_place] using h i j
    · simp [edge,aux,Query.dot_sum,Finset.sum_apply]
    · simp [edge,aux,Query.dot_sum,Finset.sum_apply]

theorem bundle_iff (L : ι → Lift m d r) (y : Vec m) :
    (bundle L).Projects y ↔
      ∃ x : ι → Vec m, (∀ i, (L i).Projects (x i)) ∧ y = ∑ i, x i := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨blocks,total⟩ := (bundle_holds L y z).mp h
    exact ⟨_,fun i => ⟨_,blocks i⟩,total⟩
  · rintro ⟨x,h,rfl⟩
    choose z hz using h
    refine ⟨pack x z,(bundle_holds _ _ _).mpr ⟨fun i => ?_,?_⟩⟩
    · rw [pack_first,pack_second]
      exact hz i
    · simp only [pack_first]

end
end TriangleFree.Lift

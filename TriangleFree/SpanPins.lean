-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanBase

@[expose] public section

namespace TriangleFree.Wiring.BookPanel
open Finset Forest.Model.BookGates
open scoped Classical
variable {n k : ℕ} (D : BookPanel n k) {v : Fin n}

theorem out_hub (u : ↥D.T) (j : Fin 2) :
    D.net.outlet (D.hub u (Fin.natAdd k j)) = some u.val := by
  change D.loc (.inr u) (Fin.natAdd k j) = some u.val
  simp only [loc,Fin.append_right]

theorem out_tip (e : ↥D.E) (out : v ∉ D.T) (j : Fin 2) :
    D.net.outlet (D.book e (tipPos v j)) = some v := by
  change D.loc (.inl e) (tipPos v j) = some v
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [tipPos_zero,tipPos_one,loc,Fin.append_left,Fin.append_right,ite_eq_right out]

theorem out_cases (q : D.net.Pin) (hit : D.net.outlet q = some v) :
    (∃ (u : ↥D.T) (j : Fin 2), u.val = v ∧ q = D.hub u (Fin.natAdd k j)) ∨
    (v ∉ D.T ∧ ∃ (e : ↥D.E) (j : Fin 2), q = D.book e (tipPos v j)) := by
  rcases q with ⟨e|u,p⟩
  · change D.loc (.inl e) p = some v at hit
    right
    revert hit
    refine Fin.addCases ?_ ?_ (p : Fin (n+n))
    · intro w h
      simp only [loc,Fin.append_left] at h
      split at h
      · contradiction
      obtain rfl := Option.some.inj h
      exact ⟨by assumption,e,0,rfl⟩
    intro w h
    simp only [loc,Fin.append_right] at h
    split at h
    · contradiction
    obtain rfl := Option.some.inj h
    exact ⟨by assumption,e,1,rfl⟩
  change D.loc (.inr u) p = some v at hit
  left
  revert hit
  refine Fin.addCases ?_ ?_ (p : Fin (k+2))
  · intro j h
    simp [loc] at h
  intro j h
  simp only [loc,Fin.append_right] at h
  exact ⟨u,j,Option.some.inj h,rfl⟩

theorem sum_out_hub (u : ↥D.T) (f : D.net.Pin → ℚ) :
    (∑ q ∈ univ.filter (fun q => D.net.outlet q = some u.val), f q) =
      ∑ j : Fin 2, f (D.hub u (Fin.natAdd k j)) := by
  let p : Fin 2 → D.net.Pin := fun j => D.hub u (Fin.natAdd k j)
  have pins : (univ.filter (fun q => D.net.outlet q = some u.val)) = univ.image p := by
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      rcases D.out_cases q h with ⟨w,j,eq,rfl⟩|⟨out,_⟩
      · obtain rfl := Subtype.ext eq
        exact ⟨j,rfl⟩
      exact (out u.property).elim
    rintro ⟨j,rfl⟩
    exact D.out_hub u j
  have inj : Function.Injective p := by
    intro i j h
    have := congrArg (fun q : D.net.Pin => q.2.val) h
    change (Fin.natAdd k i).val = (Fin.natAdd k j).val at this
    simp only [Fin.val_natAdd] at this
    omega
  rw [pins,sum_image inj.injOn]

theorem sum_out_tip (out : v ∉ D.T) (f : D.net.Pin → ℚ) :
    (∑ q ∈ univ.filter (fun q => D.net.outlet q = some v), f q) =
      ∑ e : ↥D.E, ∑ j : Fin 2, f (D.book e (tipPos v j)) := by
  let p : ↥D.E × Fin 2 → D.net.Pin := fun a => D.book a.1 (tipPos v a.2)
  have pins : (univ.filter (fun q => D.net.outlet q = some v)) = univ.image p := by
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      rcases D.out_cases q h with ⟨w,j,rfl,rfl⟩|⟨_,e,j,rfl⟩
      · exact (out w.property).elim
      exact ⟨(e,j),rfl⟩
    rintro ⟨⟨e,j⟩,rfl⟩
    exact D.out_tip e out j
  have inj : Function.Injective p := by
    rintro ⟨e,i⟩ ⟨g,j⟩ eq
    have eg : (Sum.inl e : ↥D.E ⊕ ↥D.T) = .inl g := congrArg Sigma.fst eq
    obtain rfl := Sum.inl.inj eg
    have ij : (tipPos v i).val = (tipPos v j).val :=
      congrArg (fun q : D.net.Pin => q.2.val) eq
    obtain rfl := tipPos_inj v (Fin.ext ij)
    rfl
  rw [pins,sum_image inj.injOn,Fintype.sum_prod_type]

end TriangleFree.Wiring.BookPanel

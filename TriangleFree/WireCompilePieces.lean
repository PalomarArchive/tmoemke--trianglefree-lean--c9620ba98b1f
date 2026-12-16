-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompileFlow

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Charts
variable (D : P.Charts G M w)
variable {v : P.I}

/-- A chart gives every nonzero term a destination pin and a key there.
Only two charts are involved in the reciprocity check, even for an
affine gate with many distinct readers. No global permutation is needed. -/
theorem flow_of_pieces {ι : Type} [Fintype ι]
    (piece : Fin (P.cell v).width → Transcript n m → ι → ℚ)
    (toPin : Fin (P.cell v).width → Transcript n m → ι → Fin (P.cell v).width × ι)
    (split : ∀ i x, D.Valid (D.reader ⟨v,i⟩) x →
      D.signal (D.reader ⟨v,i⟩) x ⟨v,i⟩ = ∑ t, piece i x t)
    (step : ∀ z, G.Admissible M z → ∀ i j x y,
      D.Sees (D.reader ⟨v,i⟩) x z → D.Sees (D.reader ⟨v,j⟩) y z →
      ∀ t u, piece i x t ≠ 0 → toPin i x t = (j,u) →
        toPin j y u = (i,t) ∧ piece j y u = -piece i x t) : D.Flow v := by
  let term (i j : Fin (P.cell v).width) (x : Transcript n m) (t u : ι) :=
    if toPin i x t = (j,u) then piece i x t else 0
  refine ⟨fun i j x => ∑ t, ∑ u, term i j x t u,?_,?_⟩
  · intro z hz i x hx
    rw [split i x ⟨z,hz,hx⟩,sum_comm]
    apply sum_congr rfl
    intro t _
    obtain ⟨j,u,eq⟩ : ∃ j u, toPin i x t = (j,u) := ⟨_,_,rfl⟩
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [term,eq]
    intro b _ ne
    simp [term,eq,Ne.symm ne]
  intro z hz i j x y hx hy
  change (∑ t, ∑ u, term i j x t u) = -(∑ u, ∑ t, term j i y u t)
  rw [sum_comm (f := term j i y),← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  unfold term
  by_cases a : piece i x t ≠ 0 ∧ toPin i x t = (j,u)
  · obtain ⟨dst,eq⟩ := step z hz i j x y hx hy t u a.1 a.2
    rw [ite_eq_left a.2,ite_eq_left dst,eq,neg_neg]
  have b : ¬(piece j y u ≠ 0 ∧ toPin j y u = (i,t)) := by
    rintro ⟨nz,h⟩
    obtain ⟨dst,eq⟩ := step z hz j i y x hy hx u t nz h
    exact a ⟨by rwa [eq,neg_ne_zero],dst⟩
  split_ifs with e f f
  · rw [of_not_not (fun nz => a ⟨nz,e⟩),of_not_not (fun nz => b ⟨nz,f⟩),neg_zero]
  · rw [of_not_not (fun nz => a ⟨nz,e⟩),neg_zero]
  · rw [of_not_not (fun nz => b ⟨nz,f⟩),neg_zero]
  · rw [neg_zero]

end Charts
end TriangleFree.Wiring.Panel

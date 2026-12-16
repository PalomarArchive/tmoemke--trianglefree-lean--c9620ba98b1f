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

/-- In a two-pin cell the readers can be distinct. Opposite signs on
each common record suffice, with no joint read at the cell. -/
theorem twin_flow {v : P.I} (width : (P.cell v).width = 2)
    (pair : ∀ z, G.Admissible M z → ∀ i j, i ≠ j → ∀ x y,
      D.Sees (D.reader ⟨v,i⟩) x z → D.Sees (D.reader ⟨v,j⟩) y z →
        D.signal (D.reader ⟨v,i⟩) x ⟨v,i⟩ = -D.signal (D.reader ⟨v,j⟩) y ⟨v,j⟩) :
    D.Flow v := by
  refine ⟨fun i j x => if i = j then 0 else D.signal (D.reader ⟨v,i⟩) x ⟨v,i⟩,?_,?_⟩
  · intro z _ i x _
    let a := D.signal (D.reader ⟨v,i⟩) x ⟨v,i⟩
    change a = ∑ j : Fin (P.cell v).width, if i = j then 0 else a
    have eq (j : Fin (P.cell v).width) :
        (if i = j then 0 else a) = a - (if i = j then a else 0) := by
      by_cases h : i = j <;> simp [h]
    rw [sum_congr rfl fun j _ => eq j,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,sum_ite_eq,ite_eq_left (mem_univ i),width,two_nsmul,add_sub_cancel_right]
  intro z hz i j x y hx hy
  by_cases eq : i = j
  · simp [eq]
  simp only [eq,Ne.symm eq,↓reduceIte]
  exact pair z hz i j eq x y hx hy

end Charts
end TriangleFree.Wiring.Panel

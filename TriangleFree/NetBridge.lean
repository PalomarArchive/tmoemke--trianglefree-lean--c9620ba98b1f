-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetBlocksBase

@[expose] public section

/-! A block lives on one copy. Every odd site of that block comes
from a visible odd vertex, with both occurrences of a common edge counted. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m) (M N : DoubleWord n m)
    (b : Bool) (R : Fin n → Fin n → Prop) (A : Finset (Fin n))

theorem block_other (a : Bool) (h : a ≠ b) (x : Fin n) :
    ∑ e ∈ G.block b R A, G.linkDegree M N e (a,x) = 0 := by
  apply sum_eq_zero
  rintro (⟨c,i⟩|⟨v,t⟩) he
  · have eq := ((G.block_mem b R A c i).mp he).1
    simp [linkDegree,eq,h.symm]
  · exact (G.block_slack b R A v t he).elim

theorem multi_inside {x : Fin n} {P Q : Fin n → Fin n → Bool}
    (h : Odd (multi P Q (Link R A) (component R A) x)) : x ∈ component R A := by
  by_contra outside
  have none (y) : ¬ Link R A x y := fun e => outside e.vertices.1
  simp [multi,count,none] at h

theorem block_sites {P Q : Fin n → Fin n → Bool}
    (measure : ∀ x, ∑ e ∈ G.block b R A, G.linkDegree M N e (b,x) =
      multi P Q (Link R A) (component R A) x)
    (small : (oddVerts P Q (Link R A) (component R A)).card ≤ 2) :
    (univ.filter fun x => Odd (∑ e ∈ G.block b R A, G.linkDegree M N e x)).card ≤ 2 := by
  let T := oddVerts P Q (Link R A) (component R A)
  refine (card_le_card (t := T.image (Prod.mk b)) ?_).trans (card_image_le.trans small)
  rintro ⟨a,x⟩ hx
  have k := (mem_filter.mp hx).2
  by_cases eq : a = b
  · subst a
    rw [measure] at k
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨multi_inside _ _ k,Nat.odd_iff.mp k⟩,rfl⟩
  · rw [G.block_other M N b R A a eq] at k
    exact absurd k (by decide)

end TriangleFree.Graph

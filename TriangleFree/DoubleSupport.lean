-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleWidth

@[expose] public section

/-! The bag condition can depend on the objective. Zero-price edges can
be dropped even if doing so destroys the prescribed degrees or labels in
the doubled graph. Only feasibility in the original graph is required. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m)

/-- The layout only has to cover the support of w. -/
def Narrow (k : ℕ) (w : Vec m) : Prop :=
  ∃ bags, Query.Layout (Fin n) k bags ∧
    ∀ i, w i ≠ 0 → ∃ B, bags B ∧ (G.edge i).1 ∈ B ∧ (G.edge i).2 ∈ B

theorem WidthBelow.narrow {G : Graph n m} (h : G.WidthBelow k) (w : Vec m) :
    G.Narrow k w := by
  obtain ⟨bags,l,_,pairs⟩ := h
  exact ⟨bags,l,fun i _ => pairs i⟩

def paidEdges (w : Vec m) (f : Fin n → Star m) : Word m :=
  fun i => if w i = 0 then false else G.readEdges f i

theorem paidEdges_feasible (w : Vec m) (f : Fin n → Star m)
    (pair : ∀ i, w i ≠ 0 → G.starOK (stamp {(G.edge i).1, (G.edge i).2} f)) :
    G.Feasible (G.paidEdges w f) := by
  have paid (i : Fin m) (hi : G.paidEdges w f i = true) : w i ≠ 0 := by
    intro hz
    simp [paidEdges,hz] at hi
  have ok (i : Fin m) (v : Fin n) (hv : (G.edge i).1 = v ∨ (G.edge i).2 = v)
      (hi : G.paidEdges w f i = true) : i ∈ (f v).1.val := by
    have right := (pair i (paid i hi)).1
    rw [paidEdges, ite_eq_right (paid i hi)] at hi
    have left := of_decide_eq_true hi
    rcases hv with rfl|rfl
    · exact left
    · exact (right.agree i _ _ (stamp_mem f (by simp))
        (stamp_mem f (by simp))).mp left
  constructor
  · intro v
    have sub : G.starEdges (G.paidEdges w f) v ⊆ (f v).1.val := by
      intro i h
      rw [mem_starEdges] at h
      exact ok i v h.1 h.2
    rw [← card_starEdges]
    exact_mod_cast (card_le_card sub).trans (f v).1.property
  · intro i j l ht hi hj
    apply Bool.eq_false_iff.mpr
    intro hl
    have ha := stamp_mem f (show (G.edge i).1 ∈ {(G.edge i).1,(G.edge i).2} by simp)
    have hb := stamp_mem f (show (G.edge i).2 ∈ {(G.edge i).1,(G.edge i).2} by simp)
    exact (pair i (paid i hi)).1.avoid i j l ht _ _ _ _ _ _ ha ha hb
      (ok i _ (.inl rfl) hi) (ok j _ (.inl ht.1.symm) hj) (ok l _ (.inl ht.2.1.symm) hl)

variable {w : Vec m} {test : Finset (Fin n × Star m) → Prop}
    (width : G.Narrow k w) (P : Law (Fin n) (Star m) k) (sound : Sound (G.starSpec test) P)
include width sound

theorem narrow_mixture (M : Word m) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℚ) (X : Ω → Word m),
      (∀ o, 0 ≤ q o) ∧ (∑ o, q o) = 1 ∧ (∀ o, 0 < q o → G.Feasible (X o)) ∧
        ∀ i, w i ≠ 0 → gain (G.starSpec test) M P.mass i = ∑ o, q o * diff M (X o) i := by
  obtain ⟨bags,layout,edges⟩ := width
  let empty : Small m := ⟨∅,by simp⟩
  let a₀ : Star m := (empty,empty,false,false,fun _ => 0)
  obtain ⟨Ω,inst,q,Y,nn,real⟩ := layout.realize P a₀
  refine ⟨Ω,inst,q,fun o => G.paidEdges w (Y o),nn,(real ∅ layout.empty).unit a₀,?_,?_⟩
  · intro o pos
    apply G.paidEdges_feasible
    intro i hi
    obtain ⟨B,hb,u,v⟩ := edges i hi
    have sub : {(G.edge i).1, (G.edge i).2} ⊆ B := by
      intro t ht
      rcases mem_insert.mp ht with rfl|e
      · exact u
      · exact (mem_singleton.mp e).symm ▸ v
    have size := layout.small B hb
    have pt := ((real B hb).restrict size sub).positive nn pos
    exact (sound _ (by rw [stamp_card]; exact (card_le_card sub).trans size) pt).1
  · intro i hi
    obtain ⟨B,hb,hv,_⟩ := edges i hi
    have sub : {(G.edge i).1} ⊆ B := singleton_subset_iff.mpr hv
    have read := (real B hb).restrict (layout.small B hb) sub
    simp only [gain,starSpec,← read.singleton,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    rw [sum_eq_single (Y o (G.edge i).1)]
    · simp [diff,paidEdges,hi,readEdges,mul_comm]
    · intro a _ ne
      rw [ite_eq_right (Ne.symm ne), mul_zero]
    · intro no
      exact (no (mem_univ _)).elim

theorem narrow_bound {M : Word m} (best : Best G.family w M) :
    dot w (gain (G.starSpec test) M P.mass) ≤ 0 := by
  obtain ⟨Ω,inst,q,X,nn,_,feas,eq⟩ := G.narrow_mixture width P sound M
  have term (i : Fin m) : w i * gain (G.starSpec test) M P.mass i =
      w i * ∑ o, q o * diff M (X o) i := by
    by_cases hz : w i = 0
    · simp [hz]
    · rw [eq i hz]
  simp only [dot,term,mul_sum]
  rw [sum_comm]
  apply sum_nonpos
  intro o _
  have reindex : (∑ i, w i * (q o * diff M (X o) i)) = q o * dot w (diff M (X o)) := by
    rw [dot,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [reindex, dot_diff]
  rcases (nn o).eq_or_lt with hz|pos
  · rw [← hz, zero_mul]
  · have le := best.2 _ ((G.mem_family _).mpr (feas o pos))
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr le)

end TriangleFree.Graph

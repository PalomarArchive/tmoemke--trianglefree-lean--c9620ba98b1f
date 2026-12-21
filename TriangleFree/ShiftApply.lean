-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftPacket
public import TriangleFree.Splitting

@[expose] public section

/-! A union of disjoint packets has exactly the degree change obtained by
summing their shifts. Swapping the two colours on it preserves the total
pay and the multiplicity of every original edge. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} {G : Graph n m} {T : Finset G.Page} {X Y : Word m}
    {B : Finset (Finset (Fin m))}

theorem mark_total (G : Graph n m) (X Y : Word m) :
    (∑ e, G.edgeShift X Y e) = G.degree X - G.degree Y := by
  funext v
  simp [edgeShift,degree,value,Finset.sum_apply,mul_sub,sum_sub_distrib]

theorem mark_even (G : Graph n m) (X Y : Word m) (U : Finset (Fin m)) :
    Forest.EvenStep (∑ e ∈ U, G.edgeShift X Y e) := by
  have two (i : Fin m) : ∑ v, G.incidence v i = 2 := by
    have hi (v : Fin n) : G.incidence v i =
        (if (G.edge i).1 = v then (1 : ℚ) else 0) +
        (if (G.edge i).2 = v then (1 : ℚ) else 0) := by
      unfold incidence
      by_cases h : (G.edge i).1 = v
      · subst v
        simp [(G.ordered i).ne.symm]
      · simp [h]
    norm_num [hi,sum_add_distrib]
  refine ⟨∑ e ∈ U, (((X e).toNat : ℤ) - (Y e).toNat),?_⟩
  simp only [Finset.sum_apply,edgeShift]
  rw [sum_comm,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,two]
  cases X i <;> cases Y i <;> norm_num [bit]

theorem Packets.total (h : G.Packets T X Y B) :
    (∑ i : ↥B, ∑ e ∈ i.val, G.edgeShift X Y e) = G.degree X - G.degree Y := by
  rw [← G.mark_total X Y, ← h.cover, sum_biUnion h.disjoint]
  exact sum_attach B (fun i => ∑ e ∈ i, G.edgeShift X Y e)

theorem Packets.even (_h : G.Packets T X Y B) (i : ↥B) :
    Forest.EvenStep (∑ e ∈ i.val, G.edgeShift X Y e) := G.mark_even X Y i.val

theorem patch_split (X Y : Word m) (U : Finset (Fin m)) :
    Split X Y (patch X Y U) (patch Y X U) := by
  intro e
  by_cases he : e ∈ U <;> simp [patch,he,add_comm]

theorem degree_patch (G : Graph n m) (X Y : Word m) (U : Finset (Fin m)) :
    G.degree (patch X Y U) = G.degree X - ∑ e ∈ U, G.edgeShift X Y e := by
  funext v
  rw [Pi.sub_apply,Finset.sum_apply,eq_sub_iff_add_eq]
  have sub : ∑ e ∈ U, G.edgeShift X Y e v =
      ∑ e, (G.incidence v e * bit (X e) - G.incidence v e * bit (patch X Y U e)) := by
    rw [← sum_subset (subset_univ U) (fun e _ h => by simp [patch,h])]
    exact sum_congr rfl fun e he => by simp [patch,he,edgeShift,mul_sub]
  rw [sub,sum_sub_distrib]
  unfold degree value
  ring

theorem Packets.apply (h : G.Packets T X Y B) (U : Finset ↥B) :
    ∃ A C, G.Avoids T A ∧ G.Avoids T C ∧ Split X Y A C ∧
      G.degree A = G.degree X - ∑ u ∈ U, ∑ e ∈ u.val, G.edgeShift X Y e ∧
      G.degree C = G.degree Y + ∑ u ∈ U, ∑ e ∈ u.val, G.edgeShift X Y e := by
  let D := U.image Subtype.val
  have sub : D ⊆ B := by
    intro W hW
    obtain ⟨u,_,rfl⟩ := mem_image.mp hW
    exact u.property
  have dis : Set.PairwiseDisjoint (D : Set (Finset (Fin m))) id :=
    fun _ hu _ hv ne => h.disjoint (sub hu) (sub hv) ne
  have total : (∑ e ∈ D.biUnion id, G.edgeShift X Y e) =
      ∑ u ∈ U, ∑ e ∈ u.val, G.edgeShift X Y e := by
    rw [sum_biUnion dis]
    exact sum_image (f := fun t => ∑ e ∈ t, G.edgeShift X Y e)
      (fun a _ b _ he => Subtype.ext he)
  obtain ⟨ha,hc⟩ := h.safe D sub
  refine ⟨_,_,ha,hc,patch_split X Y _,?_,?_⟩
  · rw [degree_patch,total]
  · have opp : (∑ e ∈ D.biUnion id, G.edgeShift Y X e) = -∑ e ∈ D.biUnion id, G.edgeShift X Y e := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      funext v
      simp [edgeShift]
      ring
    rw [degree_patch,opp,total,sub_neg_eq_add]

theorem packet_output (G : Graph n m) {T : Finset G.Page} {w : Vec m} {X Y A C : Word m}
    {r s r' s' : Vec n} (sp : Split X Y A C)
    (ha : (Forest.Model.mk (vacuous n) T w).Valid r' (A,()))
    (hc : (Forest.Model.mk (vacuous n) T w).Valid s' (C,())) :
    (Forest.Model.mk (vacuous n) T w).Output (X,()) (Y,()) r s r' s' := by
  refine ⟨_,_,ha,hc,?_,?_,fun e _ _ _ => (sp e).symm⟩
  · simp only [Forest.Model.pay,vacuous,add_zero,value,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add,← mul_add,sp i]
  · intro e hx hy
    change X e = false at hx
    change Y e = false at hy
    change A e = false ∧ C e = false
    specialize sp e
    cases he : A e <;> cases hf : C e <;> norm_num [bit,hx,hy,he,hf] at sp
    exact ⟨rfl,rfl⟩

end TriangleFree.Graph

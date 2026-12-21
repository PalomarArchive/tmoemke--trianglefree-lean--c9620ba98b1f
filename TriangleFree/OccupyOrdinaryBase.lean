-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBase
public import TriangleFree.ShiftUniversal

@[expose] public section

/-! At a deleted vertex every individual edgeShift has the same weak sign.
Consequently any differing incident edge forces a strictly nonzero column
there, even if both endpoints of the packet happen to coincide. -/
namespace TriangleFree.Forest.Tag
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {X Y : Word m} {v : Fin n}

theorem mark_nonpos (h : G.degree X v = 0) (Y : Word m) (e : Fin m) :
    G.edgeShift X Y e v ≤ 0 := by
  have pos (Z : Word m) (i : Fin m) : 0 ≤ G.incidence v i * bit (Z i) :=
    mul_nonneg (by unfold incidence; split <;> norm_num) (by unfold bit; split <;> norm_num)
  have le : G.incidence v e * bit (X e) ≤ G.degree X v :=
    single_le_sum (f := fun i => G.incidence v i * bit (X i))
      (fun i _ => pos X i) (mem_univ e)
  rw [edgeShift,mul_sub]
  exact sub_nonpos.mpr ((le.trans h.le).trans (pos Y e))

theorem mark_nonneg (h : G.degree Y v = 0) (X : Word m) (e : Fin m) :
    0 ≤ G.edgeShift X Y e v := by
  have le := mark_nonpos h X e
  simp only [edgeShift,mul_sub] at le ⊢
  exact sub_nonneg.mpr (sub_nonpos.mp le)

theorem marked_at_deleted {e : Fin m} {U : Finset (Fin m)} (hu : e ∈ U)
    (he : G.incidence v e = 1) (diff : X e ≠ Y e)
    (h : G.degree X v = 0 ∨ G.degree Y v = 0) : (∑ i ∈ U, G.edgeShift X Y i) v ≠ 0 := by
  have nonzero : G.edgeShift X Y e v ≠ 0 := by
    rw [edgeShift,he,one_mul]
    cases a : X e <;> cases b : Y e <;> simp [bit,a,b] at diff ⊢
  rw [Finset.sum_apply,← add_sum_erase _ _ hu]
  rcases h with hx|hy
  · have neg := lt_of_le_of_ne (mark_nonpos hx Y e) nonzero
    exact (add_neg_of_neg_of_nonpos neg (sum_nonpos fun i _ => mark_nonpos hx Y i)).ne
  · have pos := lt_of_le_of_ne (mark_nonneg hy X e) nonzero.symm
    exact (add_pos_of_pos_of_nonneg pos (sum_nonneg fun i _ => mark_nonneg hy X i)).ne'

theorem value_patch (w : Vec m) (X Y : Word m) (U : Finset (Fin m)) :
    value w (patch X Y U) = value w X - ∑ e ∈ U, w e * (bit (X e) - bit (Y e)) := by
  have sub : ∑ e ∈ U, w e * (bit (X e) - bit (Y e)) =
      ∑ e, (w e * bit (X e) - w e * bit (patch X Y U e)) := by
    rw [← sum_subset (subset_univ U) (fun e _ h => by simp [patch,h])]
    exact sum_congr rfl fun e he => by simp [patch,he,mul_sub]
  rw [sub,sum_sub_distrib]
  unfold value
  ring

variable {B : Finset (Finset (Fin m))} {T : Finset G.Page}

theorem chosen_packet (h : G.Packets T X Y B) (D : Finset ↥B) {i : ↥B} {e : Fin m}
    (hi : e ∈ i.val) : e ∈ D.biUnion Subtype.val ↔ i ∈ D := by
  refine ⟨?_,fun hd => mem_biUnion.mpr ⟨i,hd,hi⟩⟩
  intro he
  obtain ⟨j,hj,ej⟩ := mem_biUnion.mp he
  have eq : i = j := by
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (h.disjoint i.property j.property ne) hi ej
  exact eq.symm ▸ hj

theorem chosen_safe (h : G.Packets T X Y B) (D : Finset ↥B) :
    G.Avoids T (patch X Y (D.biUnion Subtype.val)) ∧
    G.Avoids T (patch Y X (D.biUnion Subtype.val)) := by
  have sub : D.image Subtype.val ⊆ B := by
    intro W hW
    obtain ⟨u,_,rfl⟩ := mem_image.mp hW
    exact u.property
  have eq : (D.image Subtype.val).biUnion id = D.biUnion Subtype.val := by
    ext e
    simp
  rw [← eq]
  exact h.safe _ sub

theorem chosen_sum (h : G.Packets T X Y B) (D : Finset ↥B)
    {α : Type} [AddCommMonoid α] (f : Fin m → α) :
    (∑ e ∈ D.biUnion Subtype.val, f e) = ∑ i ∈ D, ∑ e ∈ i.val, f e :=
  sum_biUnion (fun u _ v _ ne =>
    h.disjoint u.property v.property (fun e => ne (Subtype.ext e)))

end TriangleFree.Forest.Tag

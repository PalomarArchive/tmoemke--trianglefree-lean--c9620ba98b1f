-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftConformalParts
public import TriangleFree.ShiftUniversal

@[expose] public section

/-! Every subcollection of a single conformal partition can be swapped.
Both new degree vectors lie in the same coordinate intervals. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} {G : Graph n m} {T : Finset G.Page} {X Y : Word m}
    {C F : Finset (Finset (Fin m))}

theorem Conformal.fits_subset (h : G.Conformal T X Y C) (sub : F ⊆ C) :
    Forest.Fits (∑ e ∈ F.biUnion id, G.edgeShift X Y e) (G.degree X - G.degree Y) := by
  let d := fun U => ∑ e ∈ U, G.edgeShift X Y e
  intro v
  have fit (U) (hu : U ∈ C) := (h.small U hu).2.2 v
  have sum : (∑ U ∈ C \ F, d U v) + (∑ U ∈ F, d U v) = (G.degree X - G.degree Y) v := by
    rw [sum_sdiff sub,← Finset.sum_apply,h.total]
  rw [h.sum_mark sub,Finset.sum_apply]
  rcases le_total 0 ((G.degree X - G.degree Y) v) with hi | lo
  · have pos (U) (hu : U ∈ C) : 0 ≤ d U v := by
      simpa only [min_eq_left hi] using (fit U hu).1
    rw [min_eq_left hi,max_eq_right hi,← sum]
    exact ⟨sum_nonneg (fun _ hu => pos _ (sub hu)),
      le_add_of_nonneg_left (sum_nonneg (fun _ hu => pos _ (mem_sdiff.mp hu).1))⟩
  · have neg (U) (hu : U ∈ C) : d U v ≤ 0 := by
      simpa only [max_eq_left lo] using (fit U hu).2
    rw [min_eq_right lo,max_eq_left lo,← sum]
    exact ⟨add_le_of_nonpos_left (sum_nonpos (fun _ hu => neg _ (mem_sdiff.mp hu).1)),
      sum_nonpos (fun _ hu => neg _ (sub hu))⟩

theorem Conformal.exchange (h : G.Conformal T X Y C) (sub : F ⊆ C) :
    let D := F.biUnion id
    let A := patch X Y D
    let B := patch Y X D
    let z := ∑ e ∈ D, G.edgeShift X Y e
    G.Avoids T A ∧ G.Avoids T B ∧ Split X Y A B ∧
    G.degree A = G.degree X - z ∧ G.degree B = G.degree Y + z ∧
    (∀ v, min (G.degree X v) (G.degree Y v) ≤ G.degree A v ∧
      G.degree A v ≤ max (G.degree X v) (G.degree Y v) ∧
      min (G.degree X v) (G.degree Y v) ≤ G.degree B v ∧
      G.degree B v ≤ max (G.degree X v) (G.degree Y v)) ∧
    (∀ w, value w A + value w B = value w X + value w Y) := by
  intro D A B z
  have a : G.degree A = G.degree X - z := G.degree_patch X Y D
  have b : G.degree B = G.degree Y + z := by
    have opp : (∑ e ∈ D, G.edgeShift Y X e) = -z := by
      unfold z
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      funext v
      simp [edgeShift]
      ring
    rw [show B = patch Y X D from rfl,degree_patch,opp,sub_neg_eq_add]
  obtain ⟨ha,hb⟩ := h.safe F sub
  have sp := patch_split X Y D
  refine ⟨ha,hb,sp,a,b,?_,?_⟩
  · intro v
    have fit : Forest.Fits z (G.degree X - G.degree Y) := h.fits_subset sub
    specialize fit v
    rw [Pi.sub_apply] at fit
    rw [a,b,Pi.sub_apply,Pi.add_apply]
    rcases le_total (G.degree X v) (G.degree Y v) with le | le
    · rw [min_eq_right (sub_nonpos.mpr le),max_eq_left (sub_nonpos.mpr le)] at fit
      rw [min_eq_left le,max_eq_right le]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rw [min_eq_left (sub_nonneg.mpr le),max_eq_right (sub_nonneg.mpr le)] at fit
      rw [min_eq_right le,max_eq_left le]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro w
    simp only [value,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,← mul_add]
    exact congrArg (w i * ·) (sp i).symm

theorem Conformal.exchange_cap (h : G.Conformal T X Y C)
    (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2) (sub : F ⊆ C) :
    (∀ v, G.degree (patch X Y (F.biUnion id)) v ≤ 2) ∧
    (∀ v, G.degree (patch Y X (F.biUnion id)) v ≤ 2) := by
  have bounds := (h.exchange sub).2.2.2.2.2.1
  exact ⟨fun v => (bounds v).2.1.trans (max_le (a v) (b v)),
    fun v => (bounds v).2.2.2.trans (max_le (a v) (b v))⟩

theorem conformal_partition (G : Graph n m) {T : Finset G.Page} {X Y : Word m}
    (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (x : G.Avoids T X) (y : G.Avoids T Y) : ∃ C, G.Conformal T X Y C :=
  (G.packet_law T).conformal X Y a b x y

end TriangleFree.Graph

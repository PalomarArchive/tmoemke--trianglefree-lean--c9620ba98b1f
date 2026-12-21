-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadRegion
public import TriangleFree.ReadProbe

@[expose] public section

namespace TriangleFree.Graph
open Visible Query Query.Probe Finset
open scoped Classical
variable {n m k d : ℕ} (G : Graph n m) {M N : Word m}
    {U V : Finset (Fin n)} {s z : Record (Fin n) (Star m)}

noncomputable def chart (M : Word m) (U V : Finset (Fin n)) (d : ℕ) :
    Probe (Fin n) (Star m) (Record (Fin n) (Star m)) :=
  readTo (fun s => G.region M (reported s) U V) d ∅

theorem chart_depth (M : Word m) (U V : Finset (Fin n)) (d : ℕ) :
    (G.chart M U V d).Within d := readTo_depth _ _ _

noncomputable def restrictChart (M : Word m) (U V : Finset (Fin n))
    (z : Record (Fin n) (Star m)) : Record (Fin n) (Star m) :=
  z.filter fun p => p.1 ∈ G.region M (reported z) U V

structure Completed (M : Word m) (U V : Finset (Fin n)) (s z : Record (Fin n) (Star m)) :
    Prop where
  restriction : s = G.restrictChart M U V z
  inside : s ⊆ z
  feasible : G.Feasible (reported s)
  legal : G.starOK s
  screens : G.Screen M s
  closed : ∀ i ∈ G.region M (reported s) U V, innerQuery s i
  stable : G.centers M (reported z) U V = G.centers M (reported s) U V
  equal : ∀ v ∈ G.centers M (reported s) U V, G.around M (reported z) v = G.around M (reported s) v
  whole : G.region M (reported z) U V = G.region M (reported s) U V

variable {L : Law (Fin n) (Star m) k}

theorem chart_complete (hm : G.Feasible M) (sound : Sound (G.starSpec (G.Screen M)) L)
    (budget : z.card < k) (pos : 0 < L.mass z) (depth : 77 * U.card + 25 * V.card ≤ d)
    (r : (G.chart M U V d).Reports s z) : G.Completed M U V s z := by
  obtain ⟨ok,test⟩ := sound _ budget.le pos
  have coh := L.coherent_positive budget.le pos
  have size := (G.region_bound test.short hm (G.report_ok sound budget pos) U V).trans depth
  obtain ⟨sub,done⟩ := readTo_done (G.region_mono M U V) size r
  have hs := (card_le_card sub).trans_lt budget
  have ps := pos.trans_le (L.mass_anti sub budget.le)
  obtain ⟨ks,ts⟩ := sound _ hs.le ps
  obtain ⟨a,b,c⟩ := G.region_stable sub coh ok (M := M) (U := U) (V := V) done
  refine ⟨?_,sub,G.report_ok sound hs ps,ks,ts,done,a,b,c⟩
  unfold restrictChart
  rw [c]
  apply Subset.antisymm
  · intro p hp
    exact mem_filter.mpr ⟨sub hp,readTo_only (G.region_mono M U V) r p hp⟩
  rintro ⟨i,x⟩ h
  obtain ⟨hz,hi⟩ := mem_filter.mp h
  obtain ⟨y,hy⟩ := done i hi
  exact (coh i y x (sub hy) hz) ▸ hy

end TriangleFree.Graph

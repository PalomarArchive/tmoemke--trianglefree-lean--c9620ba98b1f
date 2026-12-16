-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftPacket

@[expose] public section

namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} {G : Graph n m} {T : Finset G.Page} {X Y : Word m}

/-- Every present forbidden page in a region has an opposite pair that
stays together in the local partition. -/
abbrev LocalPackets (G : Graph n m) (T : Finset G.Page) (X Y : Word m)
    (A : Finset (Fin m)) : Prop :=
  ∃ B : Finset (Finset (Fin m)), B.biUnion id = A ∧
    Set.PairwiseDisjoint (B : Set (Finset (Fin m))) id ∧
    (∀ U ∈ B, Forest.Step (∑ e ∈ U, G.edgeShift X Y e)) ∧
    ∀ K ∈ T, (∀ e ∈ K.val, X e = true ∨ Y e = true) → K.val ⊆ A →
      ∃ e ∈ K.val, ∃ f ∈ K.val, X e ≠ Y e ∧ X f = Y e ∧ Y f = X e ∧
        ∀ U ∈ B, (e ∈ U ↔ f ∈ U)

theorem single_region (hx : G.Avoids T X) (hy : G.Avoids T Y) {U : Finset (Fin m)}
    (small : Forest.Step (∑ e ∈ U, G.edgeShift X Y e)) : G.LocalPackets T X Y U := by
  refine ⟨{U}, by simp, by simp, by simpa using small, ?_⟩
  intro K hk onK sub
  have x := hx K hk
  have y := hy K hk
  push Not at x y
  obtain ⟨e,he,xe⟩ := x
  obtain ⟨f,hf,yf⟩ := y
  have ye := (onK e he).resolve_left (by simp [xe])
  have xf := (onK f hf).resolve_right (by simp [yf])
  refine ⟨e,he,f,hf,by simp [xe,ye],xf.trans ye.symm,by simp [yf,xe],?_⟩
  simpa using (iff_of_true (sub he) (sub hf))

/-- The synchronized opposite pair excludes a forbidden page from either patch. -/
private theorem patch_pair {K D : Finset (Fin m)} {e f : Fin m}
    (he : e ∈ K) (hf : f ∈ K) (diff : X e ≠ Y e) (xf : X f = Y e) (yf : Y f = X e)
    (together : e ∈ D ↔ f ∈ D) (full : ∀ i ∈ K, patch X Y D i = true) : False := by
  have a := full e he
  have b := full f hf
  by_cases h : e ∈ D
  · simp only [patch, ite_eq_left h, ite_eq_left (together.mp h), yf] at a b
    exact diff (b.trans a.symm)
  · simp only [patch, ite_eq_right h, ite_eq_right (mt together.mpr h), xf] at a b
    exact diff (a.trans b.symm)

/-- Disjoint regions can be partitioned independently whenever each present
forbidden page is contained in one region. -/
theorem packets_of_regions {ι : Type} [Fintype ι] (area : ι → Finset (Fin m))
    (cover : ∀ e, ∃ i, e ∈ area i)
    (apart : ∀ i j e, e ∈ area i → e ∈ area j → i = j)
    (localP : ∀ i, G.LocalPackets T X Y (area i))
    (captured : ∀ K ∈ T, (∀ e ∈ K.val, X e = true ∨ Y e = true) →
      ∃ i, K.val ⊆ area i) : ∃ B, G.Packets T X Y B := by
  classical
  unfold LocalPackets at localP
  choose B hB using localP
  have inside {i : ι} {U : Finset (Fin m)} (hu : U ∈ B i) : U ⊆ area i := by
    rw [← (hB i).1]
    exact fun _ h => mem_biUnion.mpr ⟨U,hu,h⟩
  refine ⟨univ.biUnion B, ?_, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro e
    obtain ⟨i,hi⟩ := cover e
    rw [← (hB i).1] at hi
    obtain ⟨U,hu,he⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨U,mem_biUnion.mpr ⟨i,mem_univ _,hu⟩,he⟩
  · intro U hu V hv ne
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    apply disjoint_left.mpr
    intro e eu ev
    obtain rfl := apart i j e (inside hi eu) (inside hj ev)
    exact disjoint_left.mp ((hB i).2.1 hi hj ne) eu ev
  · intro U hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    exact (hB i).2.2.1 U hi
  · intro D sub
    have safe (K : G.Page) (hk : K ∈ T)
        (full : (∀ e ∈ K.val, patch X Y (D.biUnion id) e = true) ∨
          (∀ e ∈ K.val, patch Y X (D.biUnion id) e = true)) : False := by
      have present : ∀ e ∈ K.val, X e = true ∨ Y e = true := by
        intro e he
        rcases full with all | all <;> have h := all e he <;>
          unfold patch at h <;> split at h <;> simp [h]
      obtain ⟨i,ki⟩ := captured K hk present
      obtain ⟨e,he,f,hf,diff,xf,yf,sync⟩ := (hB i).2.2.2 K hk present ki
      have lift (q t : Fin m) (hq : q ∈ K.val) (qt : ∀ U ∈ B i, q ∈ U → t ∈ U)
          (qin : q ∈ D.biUnion id) : t ∈ D.biUnion id := by
        obtain ⟨U,hu,qu⟩ := mem_biUnion.mp qin
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp (sub hu)
        obtain rfl := apart i j q (ki hq) (inside hj qu)
        exact mem_biUnion.mpr ⟨U,hu,qt U hj qu⟩
      have joined : e ∈ D.biUnion id ↔ f ∈ D.biUnion id :=
        ⟨lift e f he fun U hu => (sync U hu).mp, lift f e hf fun U hu => (sync U hu).mpr⟩
      exact full.elim (patch_pair he hf diff xf yf joined)
        (patch_pair he hf diff.symm yf xf joined)
    exact ⟨fun K hk full => safe K hk (.inl full), fun K hk full => safe K hk (.inr full)⟩

end TriangleFree.Graph

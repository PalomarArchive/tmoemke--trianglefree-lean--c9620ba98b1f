-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeLinear

@[expose] public section

/-! Pairwise transfers of selected chord charges. The source and
destination may agree and the transfer then vanishes. For reciprocity,
only pages shared by the two books need matching decisions. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {X Y : Word m}
    {s t s' t' : G.Page → Fin m} {e f : Fin m}

def Partners (P : Model G β) (T : Finset (Fin n)) (X : Word m) (t : G.Page → Fin m) : Prop :=
  ∀ K ∈ P.chords T X, t K ∈ P.treeEdges T ∧ t K ∈ K.val

theorem Allocates.partners (h : P.Allocates T X t) : P.Partners T X t :=
  fun K hk => ⟨(h K hk).1,(h K hk).2.1⟩

theorem anchor_partners (P : Model G β) (T : Finset (Fin n)) (X : Word m) :
    P.Partners T X (P.anchor T) := fun _ h => P.anchor_mem h

def PairAgree (P : Model G β) (T : Finset (Fin n)) (X Y : Word m)
    (s t s' t' : G.Page → Fin m) (e f : Fin m) : Prop :=
  ∀ K, e ∈ K.val → f ∈ K.val → (K ∈ P.chords T X ↔ K ∈ P.chords T Y) ∧
    (K ∈ P.chords T X → s K = s' K ∧ t K = t' K)

theorem PairAgree.swap (h : P.PairAgree T X Y s t s' t' e f) :
    P.PairAgree T X Y s t s' t' f e := fun K hf he => h K he hf

noncomputable def moved (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (s t : G.Page → Fin m) (e f : Fin m) : Finset G.Page :=
  (P.charged T X t e).filter (fun K => s K = f)

theorem mem_moved {K : G.Page} :
    K ∈ P.moved T X s t e f ↔ (K ∈ P.chords T X ∧ t K = e) ∧ s K = f := by
  simp only [moved,mem_filter,mem_charged]

theorem moved_eq (hs : P.Partners T X s) (ht : P.Partners T X t)
    (hs' : P.Partners T Y s') (ht' : P.Partners T Y t')
    (h : P.PairAgree T X Y s t s' t' e f) :
    P.moved T X s t e f = P.moved T Y s' t' e f := by
  ext K
  rw [mem_moved,mem_moved]
  constructor
  · rintro ⟨⟨k,eq⟩,eq'⟩
    obtain ⟨iff,same⟩ := h K (eq ▸ (ht K k).2) (eq' ▸ (hs K k).2)
    exact ⟨⟨iff.mp k,(same k).2.symm.trans eq⟩,(same k).1.symm.trans eq'⟩
  rintro ⟨⟨k,eq⟩,eq'⟩
  obtain ⟨iff,same⟩ := h K (eq ▸ (ht' K k).2) (eq' ▸ (hs' K k).2)
  exact ⟨⟨iff.mpr k,(same (iff.mpr k)).2.trans eq⟩,(same (iff.mpr k)).1.trans eq'⟩

noncomputable def chordFlow (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (s t : G.Page → Fin m) (q : G.Page → ℚ) (e f : Fin m) : ℚ :=
  (∑ K ∈ P.moved T X s t e f, q K) - ∑ K ∈ P.moved T X s t f e, q K

theorem chordFlow_reverse (q : G.Page → ℚ) (hs : P.Partners T X s) (ht : P.Partners T X t)
    (hs' : P.Partners T Y s') (ht' : P.Partners T Y t')
    (h : P.PairAgree T X Y s t s' t' e f) :
    P.chordFlow T X s t q e f = -P.chordFlow T Y s' t' q f e := by
  rw [chordFlow,chordFlow,moved_eq hs ht hs' ht' h,moved_eq hs ht hs' ht' h.swap,neg_sub]

theorem chordFlow_total (q : G.Page → ℚ) (e : Fin m)
    (hs : P.Partners T X s) (ht : P.Partners T X t) :
    (∑ f ∈ P.treeEdges T, P.chordFlow T X s t q e f) =
      (∑ K ∈ P.charged T X t e, q K) - ∑ K ∈ P.charged T X s e, q K := by
  have inv (f : Fin m) : P.moved T X s t f e = P.moved T X t s e f := by
    ext K
    rw [mem_moved,mem_moved]
    tauto
  simp only [chordFlow,inv,sum_sub_distrib]
  simp only [moved,sum_filter]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun K hk => by simp [(hs K (mem_charged.mp hk).1).1]
  rw [sum_comm]
  exact sum_congr rfl fun K hk => by simp [(ht K (mem_charged.mp hk).1).1]

end TriangleFree.Forest.Model

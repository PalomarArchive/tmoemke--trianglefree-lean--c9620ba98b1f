-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FilterBase

@[expose] public section

/-! Testing an inner splitting does not require enumeration of all words.
A split can only swap the two bits at an edge of the transcript support.
For budget k there are at most 2^(k*k) masks, independently of n and m.
A feasible incumbent improves the exponent to 4*k. -/
namespace TriangleFree.Graph
open Finset
variable {n m k : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

def transcriptEdges : Finset (Fin m) :=
  (s.biUnion fun p => G.starEdges M p.1) ∪ said s

theorem transcriptEdges_card (hm : G.Feasible M) :
    (G.transcriptEdges M s).card ≤ 4 * s.card := by
  have a := card_biUnion_le_card_mul s (fun p => G.starEdges M p.1) 2
    (fun p _ => (G.starPart hm p.1).property)
  have b := card_biUnion_le_card_mul s (fun p => p.2.1.val) 2 (fun p _ => p.2.1.property)
  unfold transcriptEdges said
  exact (card_union_le _ _).trans (by omega)

theorem transcriptEdges_powerset_card (hm : G.Feasible M) (hs : s.card ≤ k) :
    (G.transcriptEdges M s).powerset.card ≤ 2 ^ (4 * k) := by
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) ((G.transcriptEdges_card M s hm).trans (by omega))

theorem transcriptEdges_out (e : Fin m) (h : e ∉ G.transcriptEdges M s) :
    G.scanM s M e = false ∧ scanN s e = false := by
  rw [transcriptEdges, mem_union, mem_biUnion] at h
  refine ⟨?_, decide_eq_false (fun h' => h (Or.inr h'))⟩
  unfold scanM
  split
  next t =>
    apply Bool.eq_false_iff.mpr
    intro he
    rcases t with ht | ht
    · obtain ⟨a,ha⟩ := (mem_queries _ _).mp ht
      exact h (.inl ⟨(_,a),ha,(G.mem_starEdges ..).mpr ⟨.inl rfl,he⟩⟩)
    · obtain ⟨a,ha⟩ := (mem_queries _ _).mp ht
      exact h (.inl ⟨(_,a),ha,(G.mem_starEdges ..).mpr ⟨.inr rfl,he⟩⟩)
  next => rfl

def switchBits (A B : Word m) (D : Finset (Fin m)) : Word m :=
  fun i => if i ∈ D then B i else A i

theorem switch_split (A B : Word m) (D : Finset (Fin m)) :
    Split A B (switchBits A B D) (switchBits B A D) := by
  intro i
  by_cases hi : i ∈ D <;> simp [switchBits, hi, add_comm]

/-- Only internal edges on which the two views differ can change. -/
def swappable : Finset (Fin m) :=
  (G.transcriptEdges M s).filter fun i => (G.edge i).1 ∈ queries s ∧
    (G.edge i).2 ∈ queries s ∧ G.scanM s M i ≠ scanN s i

theorem splitMasks_card (hm : G.Feasible M) (hs : s.card ≤ k) :
    (G.swappable M s).powerset.card ≤ 2 ^ (4 * k) := by
  refine le_trans ?_ (G.transcriptEdges_powerset_card M s hm hs)
  rw [card_powerset, card_powerset]
  exact Nat.pow_le_pow_right (by decide) (card_filter_le _ _)

theorem splitMasks_bound (hs : s.card ≤ k) :
    (G.swappable M s).powerset.card ≤ 2 ^ (k * k) := by
  have q : (queries s).card ≤ k := card_image_le.trans hs
  have both : (G.swappable M s).image G.edge ⊆ queries s ×ˢ queries s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨_,l,r,_⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨l,r⟩
  have b := card_le_card both
  rw [card_image_of_injective _ G.simple, card_product] at b
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (b.trans (Nat.mul_le_mul q q))

theorem split_switch {A B U V : Word m} {t : Finset (Fin m)}
    (h : Split A B U V) (out : ∀ i, U i ≠ A i → i ∈ t) :
    ∃ D ∈ t.powerset, U = switchBits A B D ∧ V = switchBits B A D := by
  let D := t.filter (fun i => U i ≠ A i)
  have both (i : Fin m) : U i = switchBits A B D i ∧ V i = switchBits B A D i := by
    have d : i ∈ D ↔ U i ≠ A i := by
      rw [mem_filter]
      exact ⟨And.right,fun ne => ⟨out i ne,ne⟩⟩
    have eq := h i
    simp only [switchBits, d]
    cases ha : A i <;> cases hb : B i <;> cases hu : U i <;> cases hv : V i <;>
      simp [ha,hb,hu,hv,bit] at eq ⊢ <;> norm_num at eq
  exact ⟨D, mem_powerset.mpr (filter_subset _ _), funext (fun i => (both i).1),
    funext (fun i => (both i).2)⟩

theorem split_swappable {U V : Word m} (sp : Split (G.scanM s M) (scanN s) U V)
    (keep : ∀ e, ¬ G.innerEdge s e → U e = G.scanM s M e ∧ V e = scanN s e)
    (i : Fin m) (ne : U i ≠ G.scanM s M i) : i ∈ G.swappable M s := by
  have inside : G.innerEdge s i := by
    by_contra no
    exact ne (keep i no).1
  have diff : G.scanM s M i ≠ scanN s i := by
    intro eq
    have h := sp i
    rw [← eq] at h
    cases ha : G.scanM s M i <;> cases hu : U i <;> cases hv : V i <;>
      simp [ha,hu,hv,bit] at ne h <;> norm_num at h
  have mem : i ∈ G.transcriptEdges M s := by
    by_contra no
    obtain ⟨a,b⟩ := G.transcriptEdges_out M s i no
    exact diff (a.trans b.symm)
  exact mem_filter.mpr ⟨mem, (mem_queries ..).mpr inside.1, (mem_queries ..).mpr inside.2, diff⟩

def checkWord (U : Word m) : Bool :=
  decide ((∀ v, G.degree U v ≤ 2) ∧ ∀ i j k,
    ((G.edge i).1 = (G.edge j).1 ∧ (G.edge i).2 = (G.edge k).1 ∧
     (G.edge j).2 = (G.edge k).2) → U i = true → U j = true → U k = false)

theorem checkWord_iff (U : Word m) : G.checkWord U = true ↔ G.Feasible U := by
  rw [checkWord, decide_eq_true_eq]
  rfl

def checkMask (A B U V : Word m) : Bool :=
  decide (G.checkWord U = true → G.checkWord V = true →
    (∀ v, G.degree U v = G.degree A v) → (∀ v, G.degree V v = G.degree B v) →
    (∀ e, ¬ ((G.edge e).1 ∈ queries s ∧ (G.edge e).2 ∈ queries s) →
      U e = A e ∧ V e = B e) → (∀ e, U e = A e) ∨ (∀ e, V e = A e))

theorem checkMask_iff (A B U V : Word m) : G.checkMask s A B U V = true ↔
    (G.Feasible U → G.Feasible V → G.degree U = G.degree A → G.degree V = G.degree B →
     (∀ e, ¬ G.innerEdge s e → U e = A e ∧ V e = B e) → U = A ∨ V = A) := by
  rw [checkMask, decide_eq_true_eq]
  simp only [checkWord_iff, mem_queries, innerEdge, funext_iff]

def checkRigid : Bool :=
  let A := G.scanM s M
  let B := scanN s
  scanAll (G.swappable M s).powerset fun D =>
    G.checkMask s A B (switchBits A B D) (switchBits B A D)

theorem checkRigid_iff : G.checkRigid M s = true ↔ G.innerRigid M s := by
  simp only [checkRigid, scanAll_iff, checkMask_iff, innerRigid, ← scanM_eq, ← scanN_eq]
  constructor
  · intro test U V hu hv sp du dv keep
    obtain ⟨D,hD,rfl,rfl⟩ := split_switch sp (G.split_swappable M s sp keep)
    exact test D hD hu hv du dv keep
  · intro rigid D _ hu hv
    exact rigid _ _ hu hv (switch_split _ _ D)

end TriangleFree.Graph

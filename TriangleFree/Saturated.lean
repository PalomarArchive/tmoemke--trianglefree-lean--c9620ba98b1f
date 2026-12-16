-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Pseudoforest

@[expose] public section

/-! A set of ports closed under wires and admitting partners in their
turn components attains the density bound. Thus every participating
component and every participating wire contains exactly two of the ports. -/
namespace TriangleFree.Search

/-- Equality in the two fiber counts is forced by the inequality between
the sizes of the two images. -/
theorem tight_fibers {P V E : Type*} [DecidableEq V] [DecidableEq E]
    (T : Finset P) (v : P → V) (w : P → E)
    (bound : (T.image w).card ≤ (T.image v).card)
    (large : ∀ a ∈ T.image v, 2 ≤ (T.filter fun p => v p = a).card)
    (small : ∀ e ∈ T.image w, (T.filter fun p => w p = e).card ≤ 2) :
    (∀ a ∈ T.image v, (T.filter fun p => v p = a).card = 2) ∧
    (∀ e ∈ T.image w, (T.filter fun p => w p = e).card = 2) := by
  have hv : T.card = ∑ a ∈ T.image v, (T.filter fun p => v p = a).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hp => Finset.mem_image_of_mem v hp)
  have hw : T.card = ∑ e ∈ T.image w, (T.filter fun p => w p = e).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hp => Finset.mem_image_of_mem w hp)
  have h₁ := Finset.sum_le_sum large
  have h₂ := Finset.sum_le_sum small
  rw [← hv, Finset.sum_const, smul_eq_mul] at h₁
  rw [← hw, Finset.sum_const, smul_eq_mul] at h₂
  constructor
  · intro a ha
    apply le_antisymm _ (large a ha)
    by_contra! h
    have lt := Finset.sum_lt_sum large ⟨a,ha,h⟩
    rw [← hv, Finset.sum_const, smul_eq_mul] at lt
    omega
  · intro e he
    apply le_antisymm (small e he)
    by_contra! h
    have lt := Finset.sum_lt_sum small ⟨e,he,h⟩
    rw [← hw, Finset.sum_const, smul_eq_mul] at lt
    omega

variable {P : Type*} [DecidableEq P] {R : P → P → Prop}
    {s : P → ℤ} {mate : P → P} {T : Finset P}

def wireEnds (mate : P → P) (p : P) : Finset P := {p, mate p}

theorem wireEnds_mate (inv : Function.Involutive mate) (p : P) :
    wireEnds mate p = wireEnds mate (mate p) := by
  unfold wireEnds
  rw [inv p, Finset.pair_comm]

theorem wireEnds_subset (T : Finset P) (mate : P → P) (p : P) :
    (T.filter fun q => wireEnds mate q = wireEnds mate p) ⊆ wireEnds mate p := by
  intro q hq
  rw [← (Finset.mem_filter.mp hq).2]
  simp [wireEnds]

theorem wireEnds_small (T : Finset P) (mate : P → P) :
    ∀ e ∈ T.image (wireEnds mate), (T.filter fun p => wireEnds mate p = e).card ≤ 2 := by
  intro e he
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
  refine (Finset.card_le_card (wireEnds_subset T mate p)).trans ?_
  unfold wireEnds
  by_cases eq : p = mate p
  · rw [← eq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    decide
  exact (Finset.card_pair eq).le

/-- The participating ports need partners in their original components.
The original turns themselves need not survive a projection. -/
theorem two_ports_connected [Fintype P]
    (gen : Generic R s mate) (hs : ∀ p, s p * s p = 1)
    (inv : Function.Involutive mate) (closed : ∀ p ∈ T, mate p ∈ T)
    (paired : ∀ p ∈ T, ∃ q ∈ T, p ≠ q ∧ Relation.EqvGen R p q) :
    (∀ p ∈ T, mate p ≠ p) ∧ ∀ p ∈ T, ∀ q ∈ T, ∀ u ∈ T,
      Relation.EqvGen R p q → Relation.EqvGen R p u → p ≠ q → p ≠ u → q = u := by
  classical
  let V := Quotient (Relation.EqvGen.setoid R)
  let v : P → V := Quotient.mk (Relation.EqvGen.setoid R)
  have eqv (p q : P) : v p = v q ↔ Relation.EqvGen R p q :=
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  let : Fintype V := Fintype.ofSurjective v (fun a => Quotient.exists_rep a)
  have conn (p) : Relation.EqvGen R p (Quotient.out (v p)) :=
    (eqv _ _).mp (Quotient.out_eq (v p)).symm
  have bound : (T.image (wireEnds mate)).card ≤ (T.image v).card := by
    refine density gen hs v Quotient.out conn _ (wireEnds_mate inv) _ _ ?_ ?_
    · intro e he
      obtain ⟨p,_,eq⟩ := Finset.mem_image.mp he
      exact ⟨p,eq⟩
    intro p hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    have mem : p ∈ wireEnds mate q := by rw [eq]; simp [wireEnds]
    apply Finset.mem_image_of_mem
    rcases Finset.mem_insert.mp mem with e | e
    · exact e.symm ▸ hq
    · exact (Finset.mem_singleton.mp e).symm ▸ closed q hq
  have both {p q : P} (hp : p ∈ T) (hq : q ∈ T) (e : Relation.EqvGen R p q) :
      ({p,q} : Finset P) ⊆ T.filter fun a => v a = v p := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp,rfl⟩
    exact Finset.mem_filter.mpr ⟨hq,((eqv _ _).mpr e).symm⟩
  have large : ∀ a ∈ T.image v, 2 ≤ (T.filter fun p => v p = a).card := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,ne,rel⟩ := paired p hp
    rw [← Finset.card_pair ne]
    exact Finset.card_le_card (both hp hq rel)
  obtain ⟨vc,wc⟩ := tight_fibers T v (wireEnds mate) bound large (wireEnds_small T mate)
  constructor
  · intro p hp fixed
    have le := Finset.card_le_card (wireEnds_subset T mate p)
    rw [wc _ (Finset.mem_image_of_mem _ hp)] at le
    simp [wireEnds,fixed] at le
  intro p hp q hq u hu pq pu nq nu
  have eq := Finset.eq_of_subset_of_card_le (both hp hq pq)
    ((vc _ (Finset.mem_image_of_mem _ hp)).trans (Finset.card_pair nq).symm).le
  have mem : u ∈ ({p,q} : Finset P) := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨hu,((eqv _ _).mpr pu).symm⟩
  exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp mem).resolve_left nu.symm)).symm

theorem two_ports [Fintype P]
    (gen : Generic R s mate) (hs : ∀ p, s p * s p = 1)
    (inv : Function.Involutive mate) (closed : ∀ p ∈ T, mate p ∈ T)
    (paired : ∀ p ∈ T, ∃ q ∈ T, p ≠ q ∧ R p q) :
    (∀ p ∈ T, mate p ≠ p) ∧ ∀ p ∈ T, ∀ q ∈ T, ∀ u ∈ T,
      Relation.EqvGen R p q → Relation.EqvGen R p u → p ≠ q → p ≠ u → q = u := by
  refine two_ports_connected gen hs inv closed ?_
  intro p hp
  obtain ⟨q,hq,hn,edge⟩ := paired p hp
  exact ⟨q,hq,hn,.rel p q edge⟩

end TriangleFree.Search

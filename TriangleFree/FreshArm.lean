-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FreshReturn

@[expose] public section

/-!
The density argument for a branch at a cycle visit now applies to
any involution, including the layout with center copies. Grow a set
of wires at equality, recording that each newly added wire has
introduced a previously unseen component.
-/
namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Search

variable {P : Type*} {k : ℕ} {mate : P → P} (C : Trace mate k)
    {R : P → P → Prop} {p q : P} {i j : Fin k}

/-- Reachability from one visit, using the old turn components and
all wires except the wires of the cycle. -/
inductive Arm (C : Trace mate k) (R : P → P → Prop) (i : Fin k) :
    P → Prop
  | start : Arm C R i (C.left i)
  | inside {p q : P} : Arm C R i p → Relation.EqvGen R p q → Arm C R i q
  | wire {p : P} : Arm C R i p → (∀ j, p ≠ C.left j ∧ p ≠ C.right j) →
      Arm C R i (mate p)

variable [DecidableEq P]

def circuit : Finset (Finset (P)) :=
  Finset.univ.image (fun i => wireEnds mate (C.right i))

private theorem ends_of_wire {p q : P} (h : wireEnds mate p = wireEnds mate q) :
    p = q ∨ p = mate q := by
  have hp : p ∈ wireEnds mate q := by rw [← h]; simp [wireEnds]
  simpa [wireEnds] using hp

theorem circuit_card : C.circuit.card = k := by
  unfold circuit
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b he
  rcases ends_of_wire he with eq | eq
  · exact C.right_inj eq
  rw [C.wire] at eq
  exact (C.separate _ _ eq.symm).elim

theorem off_circuit (free : ∀ j, p ≠ C.left j ∧ p ≠ C.right j) :
    wireEnds mate p ∉ C.circuit := by
  intro h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  rcases ends_of_wire hj.symm with eq | eq
  · exact (free j).2 eq
  rw [C.wire] at eq
  exact (free _).1 eq

omit [DecidableEq P] in
theorem off_reverse (inv : Function.Involutive mate) (free : ∀ j, p ≠ C.left j ∧ p ≠ C.right j) :
    ∀ j, mate p ≠ C.left j ∧ mate p ≠ C.right j := by
  intro j
  constructor
  · obtain ⟨a,rfl⟩ := next_surjective k j
    rw [← C.wire]
    exact fun h => (free a).2 (inv.injective h)
  intro h
  apply (free (next j)).1
  rw [← C.wire, ← h, inv p]

/-- Use arbitrary vertex names. The only graph input is the density
bound for all finite sets of wires and their incident vertices. -/
private theorem arm_density (inv : Function.Involutive mate) {V : Type*} [DecidableEq V]
    (v : P → V) (same : ∀ p q, Relation.EqvGen R p q → v p = v q)
    (link : ∀ i, R (C.left i) (C.right i))
    (distinct : Function.Injective (fun i => v (C.left i)))
    (bound : ∀ (U : Finset V) (B : Finset (Finset (P))),
      (∀ e ∈ B, ∃ p, wireEnds mate p = e) →
      (∀ p, wireEnds mate p ∈ B → v p ∈ U) → B.card ≤ U.card)
    (walk : C.Arm R i p) :
    ∀ j, v p = v (C.left j) → i = j := by
  let safe (a : P) := ∀ j, v a = v (C.left j) → i = j
  suffices ∃ (U : Finset V) (B : Finset (Finset (P))),
      B.card = U.card ∧ (∀ j, v (C.left j) ∈ U) ∧
      (∀ e ∈ B, ∃ a, wireEnds mate a = e) ∧
      (∀ a, wireEnds mate a ∈ B → v a ∈ U) ∧
      (∀ a, wireEnds mate a ∈ B → wireEnds mate a ∉ C.circuit → safe a) ∧
      v p ∈ U ∧ safe p by
    obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := this
    exact ok
  induction walk with
  | start =>
    let U := Finset.univ.image fun j => v (C.left j)
    have mem (j) : v (C.left j) ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨U,C.circuit,?_,mem,?_,?_,fun _ h hn => (hn h).elim, mem i,fun _ e => distinct e⟩
    · rw [C.circuit_card]
      simp [U,Finset.card_image_of_injective _ distinct]
    · intro e he
      obtain ⟨a,_,eq⟩ := Finset.mem_image.mp he
      exact ⟨_,eq⟩
    · intro a ha
      obtain ⟨b,_,eq⟩ := Finset.mem_image.mp ha
      rcases ends_of_wire eq.symm with rfl | rfl
      · rw [← same _ _ (.rel _ _ (link b))]
        exact mem b
      rw [C.wire]
      exact mem _
  | @inside p q _ path ih =>
    obtain ⟨U,B,card,cycle,used,ends,ok,here,good⟩ := ih
    have eq := same _ _ path
    exact ⟨U,B,card,cycle,used,ends,ok,eq ▸ here,fun j e => good j (eq.trans e)⟩
  | @wire p _ free ih =>
    obtain ⟨U,B,card,cycle,used,ends,ok,here,good⟩ := ih
    by_cases mem : wireEnds mate p ∈ B
    · have hq : wireEnds mate (mate p) ∈ B := by rw [← wireEnds_mate inv p]; exact mem
      exact ⟨U,B,card,cycle,used,ends,ok,ends _ hq,ok _ hq (C.off_circuit (C.off_reverse inv free))⟩
    let B' := insert (wireEnds mate p) B
    let U' := insert (v (mate p)) U
    have used' (e) (he : e ∈ B') : ∃ a, wireEnds mate a = e := by
      rcases Finset.mem_insert.mp he with eq | h
      · exact ⟨p,eq.symm⟩
      exact used e h
    have new : v (mate p) ∉ U := by
      intro back
      have le : B'.card ≤ U.card := by
        apply bound U B' used'
        intro a ha
        rcases Finset.mem_insert.mp ha with eq | h
        · rcases ends_of_wire eq with rfl | rfl <;> assumption
        exact ends _ h
      rw [show B'.card = B.card + 1 from Finset.card_insert_of_notMem mem,card] at le
      exact Nat.not_succ_le_self _ le
    have good' : safe (mate p) := fun j e => (new (e.symm ▸ cycle j)).elim
    refine ⟨U',B',?_,fun j => Finset.mem_insert_of_mem (cycle j),used',?_,?_,
      Finset.mem_insert_self _ _,good'⟩
    · simp [B',U',mem,new,card]
    · intro a ha
      rcases Finset.mem_insert.mp ha with eq | h
      · rcases ends_of_wire eq with rfl | rfl
        · exact Finset.mem_insert_of_mem here
        exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (ends _ h)
    · intro a ha hn
      rcases Finset.mem_insert.mp ha with eq | h
      · rcases ends_of_wire eq with rfl | rfl <;> assumption
      exact ok _ h hn


/-- After deletion of the cycle wires, different visits lie in
different connected components. -/
theorem arm_unique [Fintype P] (inv : Function.Involutive mate)
    (link : ∀ i, R (C.left i) (C.right i))
    (separate : ∀ i j, Relation.EqvGen R (C.left i) (C.left j) → i = j)
    {b : P → Bool} (generic : Search.Generic R (fun z => sgn (b z)) mate)
    (walk : C.Arm R i p) (path : Relation.EqvGen R (C.left j) p) : i = j := by
  classical
  let V := Quotient (Relation.EqvGen.setoid R)
  let v : P → V := Quotient.mk (Relation.EqvGen.setoid R)
  have eqv (p q : P) : v p = v q ↔ Relation.EqvGen R p q :=
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  let : Fintype V := Fintype.ofSurjective v (fun a => Quotient.exists_rep a)
  have conn (p) : Relation.EqvGen R p (Quotient.out (v p)) :=
    (eqv _ _).mp (Quotient.out_eq (v p)).symm
  have unit (p) : sgn (b p) * sgn (b p) = 1 := by cases b p <;> decide
  exact C.arm_density inv v (fun _ _ => (eqv _ _).mpr) link
    (fun a b e => separate a b ((eqv _ _).mp e))
    (density generic unit v Quotient.out conn _ (wireEnds_mate inv))
    walk j ((eqv _ _).mpr path).symm

end TriangleFree.CycleOdd.Trace

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Link
public import TriangleFree.Saturated
public import TriangleFree.FirstProjection

@[expose] public section

/-!
Removing the cycle wires separates its visits, even when two visits
belong to the same real gate. The proof grows a subgraph at equality
in the density bound. Each new wire must bring a new turn component.
-/
namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Dual TriangleFree.Search

variable {n m k : ℕ} {W : Wires n m} (C : Trace W.rev k)
  {R : Port n m → Port n m → Prop} {p q : Port n m} {i j : Fin k}

/-- Reachability from one visit, using the old turn components and
all wires except the wires of the cycle. -/
inductive From (C : Trace W.rev k) (R : Port n m → Port n m → Prop) (i : Fin k) :
    Port n m → Prop
  | start : From C R i (C.left i)
  | inside {p q : Port n m} : From C R i p → Relation.EqvGen R p q → From C R i q
  | wire {p : Port n m} : From C R i p → (∀ j, p ≠ C.left j ∧ p ≠ C.right j) →
      From C R i (W.rev p)

def cycleWires : Finset (Finset (Port n m)) :=
  Finset.univ.image (fun i => wireEnds W.rev (C.right i))

private theorem endpoints {p q : Port n m} (h : wireEnds W.rev p = wireEnds W.rev q) :
    p = q ∨ p = W.rev q := by
  have hp : p ∈ wireEnds W.rev q := by rw [← h]; simp [wireEnds]
  simpa [wireEnds] using hp

theorem cycleWires_card : C.cycleWires.card = k := by
  unfold cycleWires
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b he
  rcases endpoints he with eq | eq
  · exact C.right_inj eq
  rw [C.wire] at eq
  exact (C.separate _ _ eq.symm).elim

theorem off_cycle (free : ∀ j, p ≠ C.left j ∧ p ≠ C.right j) :
    wireEnds W.rev p ∉ C.cycleWires := by
  intro h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  rcases endpoints hj.symm with eq | eq
  · exact (free j).2 eq
  rw [C.wire] at eq
  exact (free _).1 eq

theorem off_mate (free : ∀ j, p ≠ C.left j ∧ p ≠ C.right j) :
    ∀ j, W.rev p ≠ C.left j ∧ W.rev p ≠ C.right j := by
  intro j
  constructor
  · obtain ⟨a,rfl⟩ := next_surjective k j
    rw [← C.wire]
    exact fun h => (free a).2 (W.inv.injective h)
  intro h
  apply (free (next j)).1
  rw [← C.wire, ← h, W.inv p]

variable {C}

theorem From.reverse (toP : C.From R j p) (fromI : C.From R i p) :
    C.From R i (C.left j) := by
  induction toP with
  | start => exact fromI
  | inside _ path ih => exact ih (.inside fromI (.symm _ _ path))
  | @wire p _ free ih =>
    apply ih
    simpa only [W.inv p] using From.wire fromI (C.off_mate free)

variable (C)

/-- Use arbitrary vertex names. The only graph input is the density
bound for all finite sets of wires and their incident vertices. -/
private theorem separate_by_density {V : Type*} [DecidableEq V]
    (v : Port n m → V) (same : ∀ p q, Relation.EqvGen R p q → v p = v q)
    (link : ∀ i, R (C.left i) (C.right i))
    (distinct : Function.Injective (fun i => v (C.left i)))
    (bound : ∀ (U : Finset V) (B : Finset (Finset (Port n m))),
      (∀ e ∈ B, ∃ p, wireEnds W.rev p = e) →
      (∀ p, wireEnds W.rev p ∈ B → v p ∈ U) → B.card ≤ U.card)
    (walk : C.From R i p) :
    ∀ j, v p = v (C.left j) → i = j := by
  let safe (a : Port n m) := ∀ j, v a = v (C.left j) → i = j
  suffices ∃ (U : Finset V) (B : Finset (Finset (Port n m))),
      B.card = U.card ∧ (∀ j, v (C.left j) ∈ U) ∧
      (∀ e ∈ B, ∃ a, wireEnds W.rev a = e) ∧
      (∀ a, wireEnds W.rev a ∈ B → v a ∈ U) ∧
      (∀ a, wireEnds W.rev a ∈ B → wireEnds W.rev a ∉ C.cycleWires → safe a) ∧
      v p ∈ U ∧ safe p by
    obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := this
    exact ok
  induction walk with
  | start =>
    let U := Finset.univ.image fun j => v (C.left j)
    have mem (j) : v (C.left j) ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨U,C.cycleWires,?_,mem,?_,?_,fun _ h hn => (hn h).elim, mem i,fun _ e => distinct e⟩
    · rw [C.cycleWires_card]
      simp [U,Finset.card_image_of_injective _ distinct]
    · intro e he
      obtain ⟨a,_,eq⟩ := Finset.mem_image.mp he
      exact ⟨_,eq⟩
    · intro a ha
      obtain ⟨b,_,eq⟩ := Finset.mem_image.mp ha
      rcases endpoints eq.symm with rfl | rfl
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
    by_cases mem : wireEnds W.rev p ∈ B
    · have hq : wireEnds W.rev (W.rev p) ∈ B := by rw [← wireEnds_mate W.inv p]; exact mem
      exact ⟨U,B,card,cycle,used,ends,ok,ends _ hq,ok _ hq (C.off_cycle (C.off_mate free))⟩
    let B' := insert (wireEnds W.rev p) B
    let U' := insert (v (W.rev p)) U
    have used' (e) (he : e ∈ B') : ∃ a, wireEnds W.rev a = e := by
      rcases Finset.mem_insert.mp he with eq | h
      · exact ⟨p,eq.symm⟩
      exact used e h
    have new : v (W.rev p) ∉ U := by
      intro back
      have le : B'.card ≤ U.card := by
        apply bound U B' used'
        intro a ha
        rcases Finset.mem_insert.mp ha with eq | h
        · rcases endpoints eq with rfl | rfl <;> assumption
        exact ends _ h
      rw [show B'.card = B.card + 1 from Finset.card_insert_of_notMem mem,card] at le
      exact Nat.not_succ_le_self _ le
    have good' : safe (W.rev p) := fun j e => (new (e.symm ▸ cycle j)).elim
    refine ⟨U',B',?_,fun j => Finset.mem_insert_of_mem (cycle j),used',?_,?_,
      Finset.mem_insert_self _ _,good'⟩
    · simp [B',U',mem,new,card]
    · intro a ha
      rcases Finset.mem_insert.mp ha with eq | h
      · rcases endpoints eq with rfl | rfl
        · exact Finset.mem_insert_of_mem here
        exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (ends _ h)
    · intro a ha hn
      rcases Finset.mem_insert.mp ha with eq | h
      · rcases endpoints eq with rfl | rfl <;> assumption
      exact ok _ h hn

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  {S : Domain n m} {G : Table n m 𝕂} {A : Assignment n m}

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
/-- Removing the cycle wires disconnects distinct visits. -/
theorem branch_unique
    (link : ∀ i, Link S G A (C.left i) (C.right i))
    (separate : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (generic : Search.Generic (Link S G A) (portSign A) W.rev)
    (walk : C.From (Link S G A) i (C.left j)) : i = j := by
  classical
  let V := Quotient (Relation.EqvGen.setoid (Link S G A))
  let v : Port n m → V := Quotient.mk (Relation.EqvGen.setoid (Link S G A))
  have eqv (p q : Port n m) : v p = v q ↔ Relation.EqvGen (Link S G A) p q :=
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  let : Fintype V := Fintype.ofSurjective v (fun a => Quotient.exists_rep a)
  have conn (p) : Relation.EqvGen (Link S G A) p (Quotient.out (v p)) :=
    (eqv _ _).mp (Quotient.out_eq (v p)).symm
  exact C.separate_by_density v (fun _ _ => (eqv _ _).mpr) link
    (fun a b e => separate a b ((eqv _ _).mp e))
    (density generic (portSign_unit A) v Quotient.out conn _ (wireEnds_mate W.inv))
    walk j rfl

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem branches_disjoint
    (link : ∀ i, Link S G A (C.left i) (C.right i))
    (separate : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (generic : Search.Generic (Link S G A) (portSign A) W.rev)
    (hi : C.From (Link S G A) i p) (hj : C.From (Link S G A) j p) : i = j :=
  C.branch_unique link separate generic (hj.reverse hi)

variable {C}

theorem From.mono {T : Port n m → Port n m → Prop}
    (lift : ∀ a b, R a b → Relation.EqvGen T a b)
    (walk : C.From R i p) : C.From T i p := by
  induction walk with
  | start => exact .start
  | wire _ free ih => exact .wire ih free
  | inside prev path ih =>
    apply From.inside ih
    clear ih prev
    induction path with
    | rel a b h => exact lift a b h
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem component_link {v : Fin n} {a b : Fin m}
    (h : TurnComponent (S v) (G v) (A v) a b) :
    Relation.EqvGen (Link S G A) (v,a) (v,b) := by
  unfold TurnComponent at h
  induction h with
  | rel a b h => exact .rel _ _ ⟨rfl,h⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

variable (C)

/-- The projected table at zero charge can only split old components.
Consequently every projected branch lies in its old branch. -/
theorem project_from
    (same : ∀ i, (C.left i).1 = (C.right i).1)
    (h : ∀ v, Exchange (S v) (G v)) (ha : ∀ v, MaxWord (S v) (G v) (A v))
    (link : ∀ i, Link S G A (C.left i) (C.right i))
    (walk : C.From (Link (C.firstDomain A same S) (C.firstScore A same S G)
      (C.firstProject A same A)) i p) : C.From (Link S G A) i p := by
  refine walk.mono ?_
  rintro ⟨v,a⟩ ⟨w,b⟩ ⟨eq,t⟩
  change v = w at eq
  subst w
  exact component_link (C.first_no_merge A same h ha (fun i => (link i).2) v
    (Relation.EqvGen.rel _ _ t))

theorem projected_branch_unique
    (same : ∀ i, (C.left i).1 = (C.right i).1)
    (h : ∀ v, Exchange (S v) (G v)) (ha : ∀ v, MaxWord (S v) (G v) (A v))
    (link : ∀ i, Link S G A (C.left i) (C.right i))
    (separate : ∀ i j, Relation.EqvGen (Link S G A) (C.left i) (C.left j) → i = j)
    (generic : Search.Generic (Link S G A) (portSign A) W.rev)
    (walk : C.From (Link (C.firstDomain A same S) (C.firstScore A same S G)
      (C.firstProject A same A)) i (C.left j)) : i = j :=
  C.branch_unique link separate generic (C.project_from same h ha link walk)

end TriangleFree.CycleOdd.Trace

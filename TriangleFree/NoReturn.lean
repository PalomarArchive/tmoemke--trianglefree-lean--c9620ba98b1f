-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Roots
public import TriangleFree.Saturated

@[expose] public section

/-!
A return after the first projection would give a set of ports closed
under the old wire involution by adjoining the original cycle. All
ports have partners in their old components. Equality in the density
bound permits only two ports of each component in the union, forcing
a new turn to use a retired port.
-/

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {G : Table n m ℝ}
  {D : Finset (Port n m)} (B : FirstCycle W S G D)
  {p q : Port n m}

def cyclePorts : Finset (Port n m) :=
  Finset.univ.image B.C.left ∪ Finset.univ.image B.C.right

theorem mem_cyclePorts (p : Port n m) : p ∈ B.cyclePorts ↔
    (∃ i, B.C.left i = p) ∨ ∃ i, B.C.right i = p := by
  simp [cyclePorts]

theorem left_mem (i : Fin B.k) : B.C.left i ∈ B.cyclePorts :=
  (B.mem_cyclePorts _).mpr (.inl ⟨i,rfl⟩)

theorem right_mem (i : Fin B.k) : B.C.right i ∈ B.cyclePorts :=
  (B.mem_cyclePorts _).mpr (.inr ⟨i,rfl⟩)

theorem cyclePorts_closed (hp : p ∈ B.cyclePorts) : W.rev p ∈ B.cyclePorts := by
  rcases (B.mem_cyclePorts p).mp hp with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · obtain ⟨a,rfl⟩ := CycleOdd.next_surjective B.k i
    rw [← B.C.wire, W.inv]
    exact B.right_mem _
  rw [B.C.wire]
  exact B.left_mem _

private theorem component_edge {v : Fin n} {a b : Fin m}
    (h : TurnComponent (S v) (G v) (B.word v) a b) :
    Relation.EqvGen (Link S G B.word) (v,a) (v,b) := by
  unfold TurnComponent at h
  induction h with
  | rel a b h => exact .rel _ _ ⟨rfl,h⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A projected turn has its two ends in one original component. -/
theorem inside_original (same : ∀ i, (B.C.left i).1 = (B.C.right i).1)
    (ht : Link (B.C.firstDomain B.word same S) (B.C.firstScore B.word same S G)
      (B.C.firstProject B.word same B.word) p q) :
    Relation.EqvGen (Link S G B.word) p q := by
  obtain ⟨v,a⟩ := p
  obtain ⟨u,b⟩ := q
  obtain ⟨eq,turn⟩ := ht
  change v = u at eq
  subst u
  exact B.component_edge (B.C.first_no_merge B.word same B.start.exchange B.start.peak
    (fun i => (B.turns i).2) v (Relation.EqvGen.rel _ _ turn))

/-- Any relation inside the old components which avoids retired ports
cannot support a walk with both endpoints on the cycle. -/
theorem disjoint_support {R : Port n m → Port n m → Prop}
    (inside : ∀ a b, R a b → Relation.EqvGen (Link S G B.word) a b)
    (unused : ∀ i a, ¬ R (B.C.right i) a)
    {T : Finset (Port n m)}
    (pairs : ∀ x ∈ T, ∃ y ∈ T, x ≠ y ∧ R x y)
    (closed : ∀ x ∈ T, W.rev x ∈ T ∪ B.cyclePorts) :
    Disjoint T B.cyclePorts := by
  let U := T ∪ B.cyclePorts
  have inv (x) (hx : x ∈ U) : W.rev x ∈ U := by
    rcases Finset.mem_union.mp hx with ht | hc
    · exact closed x ht
    exact Finset.mem_union_right _ (B.cyclePorts_closed hc)
  have both (x) (hx : x ∈ U) :
      ∃ y ∈ U, x ≠ y ∧ Relation.EqvGen (Link S G B.word) x y := by
    rcases Finset.mem_union.mp hx with ht | hc
    · obtain ⟨y,hy,ne,rel⟩ := pairs x ht
      exact ⟨y,Finset.mem_union_left _ hy,ne,inside x y rel⟩
    rcases (B.mem_cyclePorts x).mp hc with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨_,Finset.mem_union_right _ (B.right_mem i), (B.turns i).ne, (B.turns i).connected⟩
    exact ⟨_,Finset.mem_union_right _ (B.left_mem i), (B.turns i).ne.symm,
      (B.turns i).symm.connected⟩
  obtain ⟨_,unique⟩ := two_ports_connected B.start.link_generic (portSign_unit _) W.inv inv both
  refine Finset.disjoint_left.mpr ?_
  intro x hx hc
  obtain ⟨y,hy,ne,rel⟩ := pairs x hx
  rcases (B.mem_cyclePorts x).mp hc with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have eq : y = B.C.right i :=
      unique _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_left _ hy)
        _ (Finset.mem_union_right _ (B.right_mem i))
        (inside _ _ rel) (B.turns i).connected ne (B.turns i).ne
    subst y
    obtain ⟨z,_,_,rz⟩ := pairs _ hy
    exact unused i z rz
  exact unused i y rel

theorem no_cycle_leg {R : Port n m → Port n m → Prop} {ok : Port n m → Prop}
    (inside : ∀ a b, R a b → Relation.EqvGen (Link S G B.word) a b)
    (unused : ∀ i a, ¬ R (B.C.right i) a)
    (sym : ∀ a b, R a b → R b a) (ne : ∀ a b, R a b → a ≠ b)
    (paired : ∀ x, ok (W.rev x) ↔ ok x)
    (hp : p ∈ B.cyclePorts) (hq : q ∈ B.cyclePorts) {k : ℕ} :
    ¬ Leg W.rev ok R p q k := by
  intro leg
  obtain ⟨T,first,_,pairs,mid⟩ := leg.support W.inv paired sym ne
  have closed (x) (hx : x ∈ T) : W.rev x ∈ T ∪ B.cyclePorts := by
    by_cases ep : x = p
    · subst x; exact Finset.mem_union_right _ (B.cyclePorts_closed hp)
    by_cases eq : x = q
    · subst x; exact Finset.mem_union_right _ (B.cyclePorts_closed hq)
    exact Finset.mem_union_left _ (mid x hx ep eq).2
  exact Finset.disjoint_left.mp (B.disjoint_support inside unused pairs closed) first hp

/-- No walk in the new search can return to any of the old cycle
ports. The two endpoints are allowed to be identical. -/
theorem no_leg (i : Fin B.k) (hp : p ∈ B.cyclePorts) (hq : q ∈ B.cyclePorts)
    {k : ℕ} : ¬ Leg (B.net i).mate (B.net i).ok (B.net i).edge p q k :=
  B.no_cycle_leg (R := Link B.dom B.score B.current) (ok := (B.net i).ok)
    (fun _ _ => B.inside_original B.same) B.retired
    (fun _ _ => Link.symm) (fun _ _ => Link.ne) (B.net i).paired hp hq

theorem no_return (i : Fin B.k) : ¬ (B.net i).Collision := by
  intro hit
  obtain ⟨p,q,k,_,endpoints,root,leg⟩ := hit.return_walk
  have hp : p ∈ B.cyclePorts := by
    rcases root with rfl | rfl
    · exact B.left_mem i
    exact B.cyclePorts_closed (B.left_mem i)
  have hq : q ∈ B.cyclePorts := by
    rcases endpoints with rfl | rfl
    · exact hp
    exact B.cyclePorts_closed hp
  exact B.no_leg i hp hq leg

end TriangleFree.Search.FirstCycle

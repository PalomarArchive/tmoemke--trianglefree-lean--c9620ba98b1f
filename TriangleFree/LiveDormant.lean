-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveBase

@[expose] public section

/-!
Run the dormant-center rule on the selected ports of precisely those
centers at which neither side of the selection is reached. All marks
of such a center have the same owner.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {p r : Port n m}

def Asleep (I : Port n m ⊕ Port n m → Prop) (r : Port n m) : Prop :=
  X.L.marked r ∧ X.c r = true ∧ chargeRate I r = 0

def ownerOf (I : Port n m ⊕ Port n m → Prop) (p : Port n m) :
    Option {r // X.Asleep I r} :=
  if h : X.Asleep I (X.anchor p) then some ⟨_,h⟩ else none

theorem unmarked_owner (I) (hp : ¬X.L.marked p) : X.ownerOf I p = none := by
  simp [ownerOf,anchor,hp,Asleep]

theorem same_owner (I) (hr : X.Asleep I r) (ha : X.anchor p = r) :
    X.ownerOf I p = some ⟨r,hr⟩ := by
  subst r
  simp [ownerOf,hr]

namespace Quiet
variable {X} (Q : X.Quiet a bad)
local notation "N" => X.net a bad
local notation "C" => Subtype (X.Asleep (Network.Input (X.net a bad)))

theorem awake_on (hp : X.L.marked p) (yes : X.A p.1 p.2 = true) (Q : X.Quiet a bad) :
    X.c p = true := by
  by_contra ne
  exact ne (Q.faulty p hp (by rw [yes]; exact Ne.symm ne)).2

include Q in
theorem sleeping_on (h : X.Asleep (N).Input p) : X.A p.1 p.2 = true := by
  obtain ⟨hp,on,rate⟩ := h
  by_contra ne
  have root := (Q.faulty p hp (by rwa [on])).1
  have hi : (N).Input (.inl p) := .start root
  unfold chargeRate at rate
  simp [hi] at rate
  split at rate <;> norm_num at rate

def rule (Q : X.Quiet a bad) : Dormant ℝ (Port n m) (C) where
  turn := Link X.S X.current X.A
  symm _ _ := Link.symm
  base := X.raw (N)
  values p := by
    rcases Q.raw_cases p with h | h
    · rw [h,Network.slope]
      split
      · exact .inr (.inr rfl)
      split
      · exact .inl rfl
      · exact .inr (.inl rfl)
    exact .inl h.1
  nonpos p q e := (add_le_add (Q.raw_le p) (Q.raw_le q)).trans
    (Network.slope_safe Q.clear Q.miss (show (N).edge (.inl p) (.inl q) from e))
  owner := X.ownerOf (N).Input
  selected := Subtype.val
  owns r := X.same_owner _ r.property (X.anchor_self r.property.1 r.property.2.1)
  fresh p r h := by
    by_cases hp : X.L.marked p
    · have h' : X.Asleep (N).Input (X.anchor p) := by
        by_contra ne
        simp [ownerOf,ne] at h
      rw [raw,ite_eq_left hp,h'.2.2,zero_mul]
    rw [X.unmarked_owner _ hp] at h
    contradiction
  live r := X.partner Q.witnesses r.property.1 (Q.sleeping_on r.property)

theorem local_turns (v : Fin n) :
    Q.rule.AtGate (fun i => (v,i)) (X.S v) (X.current v) (X.A v) := by
  refine ⟨fun _ _ h => ⟨rfl,h⟩,?_⟩
  rintro i ⟨w,j⟩ ⟨e,h⟩
  change v = w at e
  subst w
  exact ⟨j,rfl,h⟩

theorem from_copy (hp : X.L.marked p) (yes : X.A p.1 p.2 = true)
    (hi : (N).Input (.inr p)) (Q : X.Quiet a bad) :
    ∃ q, (N).Input (.inl q) ∧ Link X.S X.current X.A q p := by
  have ok := (X.real_ok (bad := bad) hp).mpr (yes.trans (Q.awake_on hp yes).symm)
  have prev {y} (h : (N).Input y) (good : (N).ok y) :
      ∃ z, (N).Input z ∧ (N).edge z ((N).mate y) := by
    cases h with
    | start root => exact (root.bad good).elim
    | step i e _ => rw [(N).inv]; exact ⟨_,i,e⟩
  have m : (N).mate (.inr p) = .inl p := X.copy_mate hp
  obtain ⟨z,i,e⟩ := prev hi (((N).paired _).mp (m.symm ▸ ok))
  rw [m] at e
  rcases z with q | q
  · exact ⟨q,i,e⟩
  exact False.elim e

theorem certified (hp : X.L.marked p) (yes : X.A p.1 p.2 = true) :
    Q.rule.Certified p := by
  have on := Q.awake_on hp yes
  by_cases copy : (N).Input (.inr p)
  · obtain ⟨q,i,e⟩ := Q.from_copy hp yes copy
    obtain ⟨one,neg⟩ := Q.follows i e
    right
    change X.raw (N) p ≠ 0 ∧ _
    refine ⟨by simp [neg],q,e.symm,?_⟩
    change X.raw (N) p + X.raw (N) q = 0
    simp [one,neg]
  by_cases hi : (N).Input (.inl p)
  · obtain ⟨q,e⟩ := X.partner Q.witnesses hp yes
    obtain ⟨one,neg⟩ := Q.follows hi e
    right
    change X.raw (N) p ≠ 0 ∧ _
    refine ⟨by simp [one],q,e,?_⟩
    change X.raw (N) p + X.raw (N) q = 0
    simp [one,neg]
  exact .inl ⟨⟨p,hp,on,by simp [chargeRate,copy,hi]⟩,rfl⟩

def speed (E : Finset (C)) (p : Port n m) : ℝ :=
  Q.rule.rates E p * directionSign (X.A p.1) p.2

theorem speed_rate (E : Finset (C)) (v i) :
    rate (fun j => Q.speed E (v,j)) (X.A v) i = Q.rule.rates E (v,i) :=
  Q.rule.signed_price E (fun j => (v,j)) (X.A v) i

theorem mark_speed (E : Finset (C)) {g} (hg : g ∈ X.L.groups)
    (hp : p ∈ g) (hr : r ∈ g) (yes : X.c r = true) :
    Q.speed E p = if h : X.Asleep (N).Input r then
      (if (⟨r,h⟩ : (C)) ∈ E then -1 else 0) else chargeRate (N).Input r := by
  have mark : X.L.marked p := ⟨g,hg,hp⟩
  have eq := X.anchor_eq hg hp hr yes
  split
  next h =>
    have on : X.A p.1 p.2 = true ↔ p = r := by
      refine ⟨fun h' => (X.now.single g hg).unique ⟨hp,Q.awake_on mark h'⟩ ⟨hr,yes⟩,?_⟩
      rintro rfl
      exact Q.sleeping_on h
    exact Q.rule.center_price (port := fun j => (p.1,j)) (X := X.A p.1) (i := p.2)
      (c := ⟨r,h⟩) E (X.same_owner _ h eq) on
  next h =>
    have no : Q.rule.owner p = none := by
      change X.ownerOf _ p = none
      simp [ownerOf,eq,h]
    unfold speed
    rw [Dormant.rates,no]
    change X.raw (N) p * directionSign (X.A p.1) p.2 = _
    rw [raw,ite_eq_left mark,eq]
    cases e : X.A p.1 p.2 <;> simp [directionSign,e]

theorem ordinary_speed (E : Finset (C)) (hp : ¬X.L.marked p) :
    Q.speed E p = (N).slope ℝ (.inl p) * directionSign (X.A p.1) p.2 := by
  have no : Q.rule.owner p = none := X.unmarked_owner _ hp
  unfold speed
  rw [Dormant.rates,no]
  change X.raw (N) p * _ = _
  rw [raw,ite_eq_right hp]

end Quiet
end
end TriangleFree.Search.Position

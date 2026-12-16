-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRoot
public import TriangleFree.Advance
public import TriangleFree.TurnsShrink

@[expose] public section

/-!
The selected copy controls every mark of a center. It distinguishes a
center reached through its selection from one reached only on other
marks. An unselected real occurrence can be an input only in the first
case. The extra negative rates in the second case are harmless.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {p r : Port n m}

/-- A root at a center is on the selected mark, whose real bit is off.
Every zero charge belongs to that root center. -/
structure Ready (a : Port n m ⊕ Port n m) (bad : X.bits a ≠ X.bits (X.L.mate a)) : Prop where
  witnesses : X.Witnessed
  faulty : ∀ p : Port n m, X.L.marked p → X.A p.1 p.2 ≠ X.c p →
    (X.net a bad).Root (.inl p) ∧ X.c p = true
  free : ∀ g ∈ X.L.groups, ∀ p ∈ g, X.p p = 0 →
    ∀ r ∈ g, X.c r = true → (X.net a bad).Root (.inr r)

structure Quiet (a : Port n m ⊕ Port n m) (bad : X.bits a ≠ X.bits (X.L.mate a)) : Prop
    extends X.Ready a bad where
  clear : ¬ (X.net a bad).Collision
  miss : ¬ (X.net a bad).Hit

def anchor (p : Port n m) : Port n m :=
  if h : X.L.marked p then (X.now.single _ h.choose_spec.1).choose else p

theorem anchor_eq {g} (hg : g ∈ X.L.groups) (hp : p ∈ g) (hr : r ∈ g)
    (yes : X.c r = true) : X.anchor p = r := by
  have h : X.L.marked p := ⟨g,hg,hp⟩
  have eq : h.choose = g := by
    by_contra ne
    exact Finset.disjoint_left.mp (X.L.apart _ h.choose_spec.1 _ hg ne) h.choose_spec.2 hp
  rw [anchor,dite_eq_left h]
  exact ((X.now.single _ h.choose_spec.1).choose_spec.2 _ ⟨eq.symm ▸ hr,yes⟩).symm

theorem anchor_self (hp : X.L.marked p) (yes : X.c p = true) : X.anchor p = p := by
  obtain ⟨_,hg,h⟩ := hp
  exact X.anchor_eq hg h h yes

def chargeRate (I : Port n m ⊕ Port n m → Prop) (r : Port n m) : ℝ :=
  if I (.inr r) then 1 else if I (.inl r) then -1 else 0

def raw (N : Network (Port n m ⊕ Port n m)) (p : Port n m) : ℝ :=
  if X.L.marked p then chargeRate N.Input (X.anchor p) * directionSign (X.A p.1) p.2
  else N.slope ℝ (.inl p)

theorem real_mate (hp : X.L.marked p) : X.L.mate (.inl p) = .inr p := by
  simp [Layout.mate,hp]

theorem copy_mate (hp : X.L.marked p) : X.L.mate (.inr p) = .inl p := by
  simp [Layout.mate,hp]

theorem real_ok (hp : X.L.marked p) :
    (X.net a bad).ok (.inl p) ↔ X.A p.1 p.2 = X.c p := by
  change X.bits (.inl p) = X.bits (X.L.mate (.inl p)) ↔ _
  rw [X.real_mate hp]
  rfl

theorem partner (wit : X.Witnessed) (hp : X.L.marked p) (yes : X.A p.1 p.2 = true) :
    ∃ q, Link X.S X.current X.A p q := by
  obtain ⟨U,hu,h⟩ := wit p hp
  have best := ((X.payment.fiber p.1).tight hu).1
  rw [← X.B.dom] at best
  obtain ⟨j,_,e,_⟩ := tight_exchange (X.exchange p.1) (X.now.peak p.1) best
    (show X.A p.1 p.2 ≠ X.B.f p.1 U p.2 by simp [yes,h])
  exact ⟨(p.1,j),rfl,e⟩

namespace Quiet
variable {X} (Q : X.Quiet a bad)
local notation "N" => X.net a bad
include Q

theorem agree (hp : X.L.marked p) (off : X.c p = false) :
    X.A p.1 p.2 = false := by
  by_contra ne
  exact Bool.false_ne_true (off.symm.trans (Q.faulty p hp (by rwa [off])).2)

theorem selected (hp : X.L.marked p) (yes : X.c p = true) :
    X.raw (N) p = (N).slope ℝ (.inl p) := by
  have m : (N).mate (.inl p) = .inr p := X.real_mate hp
  rw [raw,ite_eq_left hp,X.anchor_self hp yes,chargeRate,Network.slope,m,directionSign]
  by_cases eq : X.A p.1 p.2 = X.c p
  · have ok := (X.real_ok (bad := bad) hp).mpr eq
    rw [eq,yes]
    by_cases h : (N).Input (.inl p)
    · have no := Network.exclusive Q.clear ok h
      rw [m] at no
      simp [no,h]
    split <;> simp
  obtain ⟨root,_⟩ := Q.faulty p hp eq
  have hi : (N).Input (.inl p) := .start root
  have hc : (N).Input (.inr p) := m ▸ Network.Input.start (((N).root_mate _).mpr root)
  rw [yes] at eq
  simp [eq,hi,hc]

theorem off_input {g} (hg : g ∈ X.L.groups) (hp : p ∈ g) (hr : r ∈ g)
    (off : X.c p = false) (yes : X.c r = true) :
    (N).Input (.inl p) ↔ (N).Input (.inr r) := by
  have mark : X.L.marked p := ⟨g,hg,hp⟩
  have ok := (X.real_ok (bad := bad) mark).mpr ((Q.agree mark off).trans off.symm)
  have m : (N).mate (.inr p) = .inl p := X.copy_mate mark
  constructor
  · intro h
    have prev {y} (h : (N).Input y) (good : (N).ok y) :
        ∃ z, (N).Input z ∧ (N).edge z ((N).mate y) := by
      cases h with
      | start root => exact (root.bad good).elim
      | step i e _ => rw [(N).inv]; exact ⟨_,i,e⟩
    obtain ⟨z,i,e⟩ := prev h ok
    rw [show (N).mate (.inl p) = .inr p from X.real_mate mark] at e
    rcases z with q | q
    · exact False.elim e
    obtain ⟨k,hk,hq,hp',ne⟩ := e
    have eq : k = g := by
      by_contra neq
      exact Finset.disjoint_left.mp (X.L.apart _ hk _ hg neq) hp' hp
    have on : X.c q = true := by
      change X.c q ≠ X.c p at ne
      simpa [off] using ne
    rwa [← (X.now.single g hg).unique ⟨eq ▸ hq,on⟩ ⟨hr,yes⟩]
  intro hi
  have edge : (N).edge (.inr r) (.inr p) :=
    ⟨g,hg,hr,hp,show X.c r ≠ X.c p by simp [yes,off]⟩
  exact m ▸ (Network.output Q.clear Q.miss hi edge).2.2

theorem off_copy {g} (hg : g ∈ X.L.groups) (hp : p ∈ g) (hr : r ∈ g)
    (off : X.c p = false) (yes : X.c r = true) (hi : (N).Input (.inr p)) :
    ¬ (N).Input (.inr r) ∧ (N).Input (.inl r) := by
  have edge : (N).edge (.inr p) (.inr r) :=
    ⟨g,hg,hp,hr,show X.c p ≠ X.c r by simp [yes,off]⟩
  have h := (Network.output Q.clear Q.miss hi edge).2
  rw [show (N).mate (.inr r) = .inl r from X.copy_mate ⟨g,hg,hr⟩] at h
  exact h

theorem raw_cases (p : Port n m) :
    X.raw (N) p = (N).slope ℝ (.inl p) ∨
    (X.raw (N) p = -1 ∧ (N).slope ℝ (.inl p) = 0) := by
  by_cases mark : X.L.marked p
  · cases e : X.c p with
    | true => exact .inl (Q.selected mark e)
    | false =>
      obtain ⟨g,hg,hp⟩ := mark
      have mark : X.L.marked p := ⟨g,hg,hp⟩
      obtain ⟨r,⟨hr,yes⟩,_⟩ := X.now.single g hg
      rw [raw,ite_eq_left mark,X.anchor_eq hg hp hr yes,chargeRate,
        directionSign,Q.agree mark e,Network.slope,
        show (N).mate (.inl p) = .inr p from X.real_mate mark,
        Q.off_input hg hp hr e yes]
      by_cases hi : (N).Input (.inr p)
      · obtain ⟨no,on⟩ := Q.off_copy hg hp hr e yes hi
        simp [no,on,hi]
      by_cases h : (N).Input (.inr r) <;> by_cases k : (N).Input (.inl r) <;> simp [h,k,hi]
  exact .inl (ite_eq_right mark)

theorem raw_le (p : Port n m) : X.raw (N) p ≤ (N).slope ℝ (.inl p) := by
  rcases Q.raw_cases p with h | ⟨h,k⟩
  · exact h.le
  simp [h,k]

theorem follows {q} (hi : (N).Input (.inl p)) (e : Link X.S X.current X.A p q) :
    X.raw (N) p = 1 ∧ X.raw (N) q = -1 := by
  have t : (N).edge (.inl p) (.inl q) := e
  have one : (N).slope ℝ (.inl p) = 1 := Network.slope_input hi
  have neg : (N).slope ℝ (.inl q) = -1 := by
    linarith [Network.slope_turn (𝕂 := ℝ) Q.clear Q.miss hi t]
  constructor
  · exact ((Q.raw_cases p).resolve_right (by simp [one])).trans one
  exact ((Q.raw_cases q).resolve_right (by simp [neg])).trans neg

end Quiet
end
end TriangleFree.Search.Position

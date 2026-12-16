-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveDormant
public import TriangleFree.LiveSlope
public import TriangleFree.LiveRestart
public import TriangleFree.LiveEvent
public import TriangleFree.LiveRetention

@[expose] public section

/-!
The rates on real ports determine legal prices. They respect the
targets and every zero initial charge, and preserve the turns used
to reach new inputs. The bound includes all frozen charges.
-/
namespace TriangleFree.Search.Position.Quiet
open TriangleFree.Dual
open scoped Classical
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {p r : Port n m}
    (Q : X.Quiet a bad)
local notation "N" => X.net a bad

variable (E : Finset (Subtype (X.Asleep (X.net a bad).Input)))

theorem outer {g} (hg : g ∈ X.L.groups) (hp : p ∈ g) (hr : r ∈ g)
    (yes : X.c r = true) (h : (N).Input (.inr r)) : Q.speed E p = 1 := by
  rw [Q.mark_speed E hg hp hr yes]
  have e : chargeRate (N).Input r = 1 := by simp [chargeRate,h]
  have no : ¬ X.Asleep (N).Input r := fun f => one_ne_zero (e.symm.trans f.2.2)
  rw [dite_eq_right no,e]

theorem skew (p : Port n m) (hp : ¬ X.L.marked p) :
    Q.speed E (X.L.wire p) = -Q.speed E p := by
  have off : ¬ X.L.marked (X.L.wire p) :=
    fun m => hp ((X.L.inv p).symm.trans (X.L.marked_fixed m) ▸ m)
  have rev : (N).mate (.inl p) = .inl (X.L.wire p) := by
    change X.L.mate (.inl p) = .inl (X.L.wire p)
    rw [Layout.mate,ite_eq_right hp]
  rw [Q.ordinary_speed E hp,Q.ordinary_speed E off,← rev]
  by_cases ok : (N).ok (.inl p)
  · change X.bits (.inl p) = X.bits ((N).mate (.inl p)) at ok
    have eq := ok
    rw [rev] at eq
    change X.A p.1 p.2 = X.A (X.L.wire p).1 (X.L.wire p).2 at eq
    rw [Network.slope_pair Q.clear ok]
    simp only [directionSign,eq,neg_mul]
  have hm := mt ((N).paired _).mp ok
  by_cases root : (N).Root (.inl p)
  · have hi : (N).Input (.inl p) := .start root
    have hi' : (N).Input ((N).mate (.inl p)) := .start (((N).root_mate _).mpr root)
    rw [Network.slope_input hi,Network.slope_input hi',one_mul,one_mul]
    change X.bits (.inl p) ≠ X.bits ((N).mate (.inl p)) at ok
    rw [rev] at ok
    change X.A p.1 p.2 ≠ X.A (X.L.wire p).1 (X.L.wire p).2 at ok
    cases ex : X.A p.1 p.2 <;> cases ey : X.A (X.L.wire p).1 (X.L.wire p).2 <;>
      simp [ex,ey,directionSign] at ok ⊢
  rw [Network.slope_bad ok root,Network.slope_bad hm (mt ((N).root_mate _).mp root)]
  simp

theorem legal : X.L.Legal (Q.speed E) := by
  refine X.L.legal_of_constant ?_ (Q.skew E)
  intro g hg u hu v hv
  obtain ⟨r,⟨hr,yes⟩,_⟩ := X.now.single g hg
  rw [Q.mark_speed E hg hu hr yes,Q.mark_speed E hg hv hr yes]

theorem root_speed (z) (root : (N).Root z) (on : X.bits z = true) :
    X.velocity (Q.speed E) z = -1 := by
  rcases z with p | p
  · by_cases hp : X.L.marked p
    · have eq := Q.awake_on hp on
      exact (root.bad ((X.real_ok hp).mpr ((show X.A p.1 p.2 = true from on).trans eq.symm))).elim
    have hi : (N).Input (.inl p) := .start root
    change X.A p.1 p.2 = true at on
    rw [velocity,Q.ordinary_speed E hp,Network.slope_input hi]
    simp [directionSign,on]
  have hp : X.L.marked p := by
    by_contra off
    apply root.bad
    change X.bits (.inr p) = X.bits (X.L.mate (.inr p))
    rw [Layout.mate,ite_eq_right off]
  rw [velocity,ite_eq_left hp]
  obtain ⟨g,hg,hp⟩ := hp
  rw [Q.outer E hg hp hp on (.start root)]

theorem target_speed (z) (target : (N).Target z) :
    X.velocity (Q.speed E) z = 0 := by
  rcases z with p | p
  · have off : ¬X.L.marked p := fun hp => Q.others p hp target
    rw [velocity,Q.ordinary_speed E off,Network.slope_bad target.1 target.2,zero_mul]
  exact (Q.no_copy p target).elim

theorem tracks (p q : Port n m) (hi : (N).Input (.inl p)) (e : Link X.S X.current X.A p q) :
    rate (fun i => Q.speed E (p.1,i)) (X.A p.1) p.2 +
      rate (fun i => Q.speed E (q.1,i)) (X.A q.1) q.2 = 0 := by
  obtain ⟨one,neg⟩ := Q.follows hi e
  have hp : Q.rule.base p = 1 := one
  have hq : Q.rule.base q = -1 := neg
  rw [Q.speed_rate,Q.speed_rate,Prod.mk.eta,Prod.mk.eta,
    Q.rule.unchanged E (by simp [hp]),Q.rule.unchanged E (by simp [hq]),hp,hq]
  norm_num

theorem speed_bound (p : Port n m) : Q.speed E p = -1 ∨ Q.speed E p = 0 ∨ Q.speed E p = 1 := by
  rcases Q.rule.rates_values E p with e | e | e <;>
    cases h : X.A p.1 p.2 <;> simp [speed,e,directionSign,h]

theorem direction (done : Q.rule.Finished E) : X.Direction (Q.speed E) := by
  refine ⟨Q.legal E,?_,?_,?_,X.live_slope (Q.legal E) (Q.root_speed E) (Q.target_speed E)⟩
  · rintro p ⟨g,hg,hp⟩ zero
    obtain ⟨r,⟨hr,yes⟩,_⟩ := X.now.single g hg
    rw [Q.outer E hg hp hr yes (.start (Q.free g hg _ hp zero r hr yes))]
    exact zero_lt_one
  · intro v i j turn
    rw [Q.speed_rate,Q.speed_rate]
    exact Q.rule.turn_nonpos done.1 ((Q.local_turns v).1 i j turn)
  intro p marked yes
  exact Q.rule.local_neutral done (Q.local_turns p.1) (Q.certified marked yes)

end
end TriangleFree.Search.Position.Quiet

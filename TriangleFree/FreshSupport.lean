-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FreshTurn
public import TriangleFree.Saturated

@[expose] public section

/-!
For a return in the new layout, retain its real arguments with their
old wire mates and adjoin the cycle. This forgets the turns of the new
center. An inherited mark is paired in the old component of the
absorbed center, even if its center copy is absent from the return.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
  {X Y : Position W D K} {T : X.L.Round k} {r p q : Port n m}
  {U : Finset (Port n m ⊕ Port n m)}

theorem center_path {g : Finset (Port n m)} (hg : g ∈ X.L.groups)
    (hp : p ∈ g) (hq : q ∈ g) : Relation.EqvGen X.turn (.inr p) (.inr q) := by
  obtain ⟨a,⟨ha,bit⟩,uniq⟩ := X.now.single g hg
  have join (b) (hb : b ∈ g) : Relation.EqvGen X.turn (.inr b) (.inr a) := by
    by_cases h : X.c b = true
    · rw [uniq b ⟨hb,h⟩]
      exact .refl _
    exact .rel _ _ ⟨g,hg,hb,ha,fun eq => h (eq.trans bit)⟩
  exact .trans _ _ _ (join p hp) (.symm _ _ (join q hq))

namespace Step

/-- The two legs of the putative collision give such a support.
We allow missing mates at *any* of the new marks. -/
structure ReturnSet (T : X.L.Round k) (Y : Position W D K)
    (U : Finset (Port n m ⊕ Port n m)) : Prop where
  partner : ∀ z ∈ U, ∃ t ∈ U, Y.turn z t
  real : ∀ p, Sum.inl p ∈ U → p ∉ T.fresh → Y.L.mate (.inl p) ∈ U
  clone : ∀ p, Sum.inr p ∈ U → p ∉ T.fresh → Y.L.mate (.inr p) ∈ U

theorem ReturnSet.real_partner (h : ReturnSet T Y U) (hp : Sum.inl p ∈ U) :
    ∃ q, Sum.inl q ∈ U ∧ Link Y.S Y.current Y.A p q := by
  obtain ⟨q,hq,e⟩ := h.partner _ hp
  cases q with
  | inl b => exact ⟨b,hq,e⟩
  | inr _ => exact False.elim e

/-- Only the old mates of real arguments participate in the lift.
A center occurrence at an ordinary real site need not have existed
before the contraction. -/
noncomputable def prior (T : X.L.Round k) (U : Finset (Port n m ⊕ Port n m)) :=
  Finset.univ.filter fun z => ¬T.off z ∨
    (∃ p, Sum.inl p ∈ U ∧ z = Sum.inl p) ∨ ∃ p, Sum.inl p ∈ U ∧ z = X.L.mate (.inl p)

theorem prior_on {z} (on : ¬T.off z) : z ∈ prior T U :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl on⟩

theorem prior_left (i : Fin k) : T.C.left i ∈ prior T U :=
  prior_on fun off => (off i).1 rfl

theorem prior_right (i : Fin k) : T.C.right i ∈ prior T U :=
  prior_on fun off => (off i).2 rfl

theorem prior_real (hp : Sum.inl p ∈ U) : Sum.inl p ∈ prior T U :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr (.inl ⟨p,hp,rfl⟩)⟩

theorem prior_closed (z) (hz : z ∈ prior T U) : X.L.mate z ∈ prior T U := by
  rcases (Finset.mem_filter.mp hz).2 with on | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · exact prior_on (mt (T.off_mate z).mp on)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr (.inr ⟨p,hp,rfl⟩)⟩
  rw [X.L.mate_inv]
  exact prior_real hp

theorem prior_center (hm : X.L.marked p) (hp : Sum.inl p ∈ U) :
    Sum.inr p ∈ prior T U := by
  have h := prior_closed _ (prior_real (T := T) hp)
  rwa [Layout.mate,ite_eq_left hm] at h

variable (step : X.Step T Y r)
include step

theorem prior_paired (h : ReturnSet T Y U) (z) (hz : z ∈ prior T U) :
    ∃ w ∈ prior T U, z ≠ w ∧ Relation.EqvGen X.turn z w := by
  have real (a) (ha : Sum.inl a ∈ U) :
      ∃ w ∈ prior T U, Sum.inl a ≠ w ∧ Relation.EqvGen X.turn (.inl a) w := by
    obtain ⟨b,hb,e⟩ := h.real_partner ha
    exact ⟨_,prior_real hb,fun eq => e.ne (Sum.inl.inj eq),step.real_inside e⟩
  by_cases on : T.off z
  · rcases (Finset.mem_filter.mp hz).2 with no | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (no on).elim
    · exact real p hp
    have away := (T.off_mate _).mp on
    by_cases hm : X.L.marked p
    · rw [Layout.mate,ite_eq_left hm] at on ⊢
      obtain ⟨g,hg,gp⟩ := hm
      by_cases old : g ∈ T.untouched
      · have mem : g ∈ Y.L.groups := by
          rw [step.layout]
          exact (T.mem_next step.pos).mpr (.inr old)
        have keep (a) (ha : a ∈ g) : a ∉ T.fresh := fun hf =>
          Finset.disjoint_left.mp (T.fresh_apart old) hf ha
        have inr := h.real p hp (keep p gp)
        rw [Layout.mate,ite_eq_left (show Y.L.marked p from ⟨g,mem,gp⟩)] at inr
        obtain ⟨q,hq,e⟩ := h.partner _ inr
        cases q with
        | inl _ => exact False.elim e
        | inr q =>
          obtain ⟨f,hf,fp,fq,ne⟩ := e
          have eq : f = g := by
            by_contra diff
            exact Finset.disjoint_left.mp (Y.L.apart _ hf _ mem diff) fp gp
          subst f
          have inl := h.clone q hq (keep q fq)
          rw [Layout.mate,ite_eq_left (show Y.L.marked q from ⟨g,mem,fq⟩)] at inl
          exact ⟨_,prior_center ⟨g,hg,fq⟩ inl,fun e => ne (congrArg Y.bits e),
            center_path hg gp fq⟩
      have ex : ∃ i, T.visit i = some g := by
        by_contra none
        exact old (T.mem_untouched.mpr ⟨hg,fun i e => none ⟨i,e⟩⟩)
      obtain ⟨i,hi⟩ := ex
      obtain ⟨_,a,ha,_,_,hl,_⟩ := T.center i g hi
      exact ⟨_,prior_left i,(on i).1,by rw [hl]; exact center_path hg gp ha⟩
    obtain ⟨no,eq⟩ := step.old_ordinary away hm
    rw [Layout.mate,ite_eq_right hm]
    have mem := h.real p hp no
    rw [eq] at mem
    exact real _ mem
  unfold Layout.Round.off at on
  push Not at on
  obtain ⟨i,hit⟩ := on
  by_cases eq : z = T.C.left i
  · subst z
    exact ⟨_,prior_right i,T.C.separate i i,.rel _ _ (step.allowed.turns i)⟩
  have he : z = T.C.right i := by tauto
  subst z
  exact ⟨_,prior_left i,(T.C.separate i i).symm,.symm _ _ (.rel _ _ (step.allowed.turns i))⟩

end Step
end TriangleFree.Search.Position

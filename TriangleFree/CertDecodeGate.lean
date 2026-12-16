-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeBase
public import TriangleFree.CertTrace

@[expose] public section

namespace TriangleFree.Search
open TriangleFree.Dual

private theorem changes_empty {n m : ℕ} {S : Domain n m} {G : Table n m ℝ}
    (empty : ¬∃ A, accepts S A) {x : Port n m → ℤ} {z : ℝ} (h : Changes S G x z) :
    x = 0 := by
  induction h with
  | zero => rfl
  | pair X Y hx _ => exact (empty ⟨X,hx⟩).elim
  | add _ _ h g => rw [h,g,add_zero]
  | scale k _ h => rw [h,smul_zero]

/-- A real visit has a nonzero signed pivot. Thus its certificate alone
guarantees an accepted word at every gate, including unrelated gates. -/
theorem Layout.Round.Certified.accepted {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ}
    {A : Assignment n m} {c : Port n m → Bool} {L : Layout (Port n m)} {T : L.Round k}
    (cert : T.Certified A S G c) {v : Fin n} {s : ParitySite m} (hs : s ∈ T.sites A v) :
    ∃ B, accepts S B := by
  by_contra no
  obtain ⟨a,l,r,_⟩ := T.mem_sites A hs
  have zero := congrFun (changes_empty no (cert a).1) (v,s.i)
  have diff : Sum.inl (v,s.i) ≠ (Sum.inl (v,s.j) : Port n m ⊕ Port n m) :=
    fun e => T.C.separate a a (by rw [l,r,e])
  simp only [CycleOdd.Trace.pivot,Pi.add_apply,Pi.smul_apply,unit,l,r,
    ite_eq_right diff,Pi.zero_apply,smul_eq_mul,mul_zero,add_zero] at zero
  rcases Bool.eq_false_or_eq_true (directions A c (.inl (v,s.i))) with h | h <;>
    simp [CycleOdd.sgn,h] at zero

end TriangleFree.Search

/-!
The names of distinct visits really are different. At a visit its
first child varies in a fiber of the output. Every later name is
constant on that fiber. The selected orientation is determined by
the projection, using the single row of this step.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey ones)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Cut W D K} {v : Fin n} {B C : Word m} {A : Assignment n m}
    {T : X.L.Round k} {r : Port n m} {s t : ParitySite m}
    {π : Fin n → Finset (GateKey m)}

theorem GateStack.gate_stable (path : X.GateStack π Y) (eq : X.B.f v B = X.B.f v C) :
    Y.B.f v B = Y.B.f v C := by
  induction path with
  | start => exact eq
  | move _ _ ih => exact ih
  | push _ step _ ih => rw [step.sites]; simp only [Layout.Round.mapped,Function.comp_apply,ih]

theorem GateStack.subset (path : X.GateStack π Y) : X.H ⊆ Y.H := by
  induction path with
  | start => exact Finset.Subset.refl _
  | move _ _ ih => exact ih
  | push _ step _ ih => rw [step.row]; exact ih.trans (Finset.subset_insert _ _)

namespace Step
variable (step : X.Step T Y r)
include step

theorem domain_nonempty (hs : s ∈ T.sites X.A v) (w : Fin n) : (D w).Nonempty := by
  obtain ⟨R,ok⟩ := step.allowed.certified.accepted hs
  have hw := ok w
  rw [X.B.dom] at hw
  obtain ⟨U,hu,_⟩ := Finset.mem_image.mp hw
  exact ⟨U,hu⟩

theorem attains_gate (hs : s ∈ T.sites X.A v) (top : MaxWord (D v) (Z.paid v) B) :
    ∃ U, Z.Attains U ∧ U v = B := by
  have peak (w : Fin n) : ∃ U, MaxWord (D w) (Z.paid w) U :=
    (D w).exists_max_image (Z.paid w) (step.domain_nonempty hs w)
  choose R best using peak
  let U : Assignment n m := fun w => if w = v then B else R w
  refine ⟨U,Z.attains_of_peak ?_,by simp [U]⟩
  intro w
  by_cases eq : w = v
  · subst w
    simpa [U,paid] using top
  simpa [U,eq,paid] using best w

theorem gate_project (v : Fin n) (B : Word m) :
    T.proj X.A v (X.B.f v B) = Y.B.f v B := by
  rw [step.sites]
  rfl

theorem gate_flip (hs : s ∈ T.sites X.A v)
    (changed : X.B.f v C = flip (X.B.f v B) s.i s.j) : Y.B.f v C = Y.B.f v B := by
  rw [← step.gate_project,← step.gate_project,changed,Layout.Round.proj,
    ParitySites.flip_at (T.sites_pairwise X.A v) hs]

theorem gate_test (hs : s ∈ T.sites X.A v) :
    ∃ B C, X.B.f v C = flip (X.B.f v B) s.i s.j ∧ Y.B.f v B = Y.B.f v C := by
  obtain ⟨B,C,diff⟩ := step.test v s hs
  exact ⟨B,C,diff,(step.gate_flip hs diff).symm⟩

theorem gate_varies (hs : s ∈ T.sites X.A v) :
    ∃ B C, Y.B.f v B = Y.B.f v C ∧ (X.gateKey Y v s).1 B ≠ (X.gateKey Y v s).1 C := by
  obtain ⟨B,C,change,eq⟩ := step.gate_test hs
  exact ⟨B,C,eq,by simp [gateKey,change,flip]⟩

omit step in
theorem gate_apart (hs : s ∈ T.sites X.A v) (ht : t ∈ T.sites X.A v) : t.i ≠ s.j := by
  obtain ⟨j,_,h,_⟩ := T.mem_sites X.A hs
  obtain ⟨i,l,_⟩ := T.mem_sites X.A ht
  exact fun e => T.C.separate i j (by rw [l,h,e])

theorem gate_distinct (hs : s ∈ T.sites X.A v) (ht : t ∈ T.sites X.A v)
    (ne : t.i ≠ s.i) : X.gateKey Y v t ≠ X.gateKey Y v s := by
  obtain ⟨B,C,change,_⟩ := step.gate_test hs
  intro eq
  have first (U) : X.B.f v U t.i = X.B.f v U s.i := congrFun (congrArg Prod.fst eq) U
  have h := first C
  simp [change,flip,ne,gate_apart hs ht,first B] at h

theorem gate_ext {F : Word m} (same : Y.B.f v B = T.proj X.A v F)
    (agree : ∀ s ∈ T.sites X.A v, X.B.f v B s.i = F s.i) : X.B.f v B = F := by
  rw [← step.gate_project] at same
  funext i
  by_cases away : T.away (v,i)
  · have eq : T.proj X.A v (X.B.f v B) i = X.B.f v B i :=
      T.project_outside X.A (fun _ => X.B.f v B) _ away
    rw [← eq,same]
    exact T.project_outside X.A (fun _ => F) (v,i) away
  obtain ⟨s,hs,rfl | rfl⟩ := step.site_of_used away
  · exact agree _ hs
  have mark := congrFun same s.i
  rw [Layout.Round.proj,ParitySites.simultaneous (T.sites_pairwise X.A v) _ s hs |>.1,
    ParitySites.simultaneous (T.sites_pairwise X.A v) F s hs |>.1,agree s hs] at mark
  exact Bool.xor_right_inj.mp (Bool.xor_right_inj.mp mark)

theorem gate_single (path : Y.GateStack π Z)
    (rows : ∀ h ∈ Z.H, h ∉ X.H → ones A h = 1) {p q : Port n m}
    (hp : p ∈ T.fresh) (hq : q ∈ T.fresh)
    (on : Y.B.project A p.1 p.2 = true) (yes : Y.B.project A q.1 q.2 = true) : p = q := by
  have label : T.newRow X.B X.A X.c = T.fresh.image Y.B.frame.lab := by rw [step.labels]; rfl
  have mem : T.newRow X.B X.A X.c ∈ Y.H := by rw [step.row]; exact Finset.mem_insert_self _ _
  have one := rows _ (path.subset mem) step.new
  rw [label,ones,Finset.card_eq_one] at one
  obtain ⟨t,eq⟩ := one
  have only (a) (ha : a ∈ T.fresh) (h : Y.B.project A a.1 a.2 = true) : Y.B.frame.lab a = t := by
    have live := Y.L.live_mark step.fresh_group ha
    rw [← Finset.mem_singleton,← eq,Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ ha,?_⟩
    change Y.B.f a.1 (A a.1) a.2 = true at h
    rw [readTest,Y.B.frame.gate a live,Y.B.frame.reads a live,ite_eq_left h]
  exact Y.B.frame.inj _ _ (Y.L.live_mark step.fresh_group hp) (Y.L.live_mark step.fresh_group hq)
    ((only p hp on).trans (only q hq yes).symm)

theorem gate_rigid (path : Y.GateStack π Z)
    (rows : ∀ h ∈ Z.H, h ∉ X.H → ones A h = 1)
    (top : MaxWord (D v) (Z.paid v) B) (other : MaxWord (D v) (Z.paid v) C)
    (proj : Y.B.f v B = Y.B.project A v) (same : Y.B.f v C = Y.B.f v B)
    (hs : s ∈ T.sites X.A v) (on : Y.B.f v B s.i = true) :
    X.B.f v B s.i = X.B.f v C s.i := by
  obtain ⟨U,hu,rfl⟩ := step.attains_gate hs top
  obtain ⟨V,hv,rfl⟩ := step.attains_gate hs other
  obtain ⟨i,st⟩ := path.stack
  obtain ⟨j,l,h,_⟩ := T.mem_sites X.A hs
  refine (step.rigid st hu hv v same.symm l h on ?_).1
  intro t ne e he
  apply Bool.eq_false_iff.mpr
  intro yes
  have eq := step.gate_single path rows (T.fresh_of_left he) (T.fresh_of_left l)
    (by change Y.B.project A v e = true; rw [← proj]; exact yes)
    (by change Y.B.project A v s.i = true; rw [← proj]; exact on)
  exact ne (T.C.left_inj (by rw [he,l,eq]))

end Step
end TriangleFree.Search.Cut

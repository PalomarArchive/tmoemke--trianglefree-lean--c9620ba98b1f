-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DecodeBase

@[expose] public section

/-!
The names of distinct visits really are different. At a visit its
first child varies in a fiber of the output. Every later name is
constant on that fiber. The selected orientation is determined by
the projection, using the single row of this step.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Position W D K} {v : Fin n} {B C : Word m} {A : Assignment n m}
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

theorem attains_gate (top : MaxWord (D v) (Z.paid v) B) :
    ∃ U, Z.Attains U ∧ U v = B := by
  obtain ⟨A,best,_⟩ := Z.lift
  let U : Assignment n m := fun w => if w = v then B else A w
  refine ⟨U,Z.attains_of_peak ?_,by simp [U]⟩
  intro w
  by_cases eq : w = v
  · subst w
    simpa [U,paid] using top
  simpa [U,eq] using best w

namespace Step
variable (step : X.Step T Y r)
include step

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
  have turn := step.base_turn hs
  rw [step.layer_start] at turn
  have h := turn.2
  have h' := X.now.peak v
  rw [X.B.dom] at h h'
  obtain ⟨B,_,eq,_⟩ := (X.payment.fiber v).lift h'
  obtain ⟨C,_,eq',_⟩ := (X.payment.fiber v).lift h
  have diff : X.B.f v C = flip (X.B.f v B) s.i s.j := by rw [eq,eq']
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
  obtain ⟨U,hu,rfl⟩ := attains_gate top
  obtain ⟨V,hv,rfl⟩ := attains_gate other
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
end TriangleFree.Search.Position

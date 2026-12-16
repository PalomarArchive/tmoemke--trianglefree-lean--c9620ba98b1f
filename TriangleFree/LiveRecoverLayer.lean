-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecovery

@[expose] public section

/-!
Prescribe the orientations at one layer, retaining the terminal paid
maximum and every test of a later row. Only the single-site reversals
at the original gate are assumed. In particular no extension to a
globally consistent assignment is assumed.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k i : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {U B : Assignment n m}
    {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    (rev : X.Reversible T Y Z) (recov : Y.Recovered Z U)

include step rev recov

theorem orient_original (maps : T.project X.A B = Y.B.project U)
    (fixed : ∀ v, ∀ s ∈ T.sites X.A v, Y.B.project U v s.i = true →
      X.B.project U v s.i = B v s.i) (v : Fin n) :
    ∃ V, MaxWord (D v) (Z.paid v) V ∧ X.B.f v V = B v := by
  have realize (I : Finset (Fin m)) :
      ∃ V, MaxWord (D v) (Z.paid v) V ∧ Y.B.f v V = Y.B.project U v ∧
        ∀ s ∈ T.sites X.A v, s.i ∈ I ∨ Y.B.project U v s.i = true → X.B.f v V s.i = B v s.i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨_,recov.peak v,rfl,fun _ hs h => fixed v _ hs (by simpa using h)⟩
    | @insert i I _ ih =>
      obtain ⟨V,hV,pV,done⟩ := ih
      by_cases good : ∀ s ∈ T.sites X.A v, s.i = i → X.B.f v V s.i = B v s.i
      · refine ⟨_,hV,pV,fun t ht h => ?_⟩
        rcases h with mem | yes
        · rcases Finset.mem_insert.mp mem with e | e
          · exact good _ ht e
          · exact done _ ht (.inl e)
        exact done _ ht (.inr yes)
      push Not at good
      obtain ⟨s,hs,rfl,ne⟩ := good
      have off : Y.B.project U v s.i = false := Bool.eq_false_iff.mpr fun h => ne (done _ hs (.inr h))
      obtain ⟨V',hV',change⟩ := rev U recov v V hV pV s hs off
      obtain ⟨j,l,h,_⟩ := T.mem_sites X.A hs
      have pV' : Y.B.f v V' = Y.B.project U v := by
        rw [← pV,step.sites]
        change T.proj X.A v (X.B.f v V') = T.proj X.A v (X.B.f v V)
        rw [change,Layout.Round.proj,ParitySites.flip_at (T.sites_pairwise X.A v) hs]
      refine ⟨V',hV',pV',fun t ht hit => ?_⟩
      rw [change]
      by_cases eq : t.i = s.i
      · rw [eq]
        simp only [flip,true_or,↓reduceIte]
        exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ ne
      obtain ⟨u,l',_⟩ := T.mem_sites X.A ht
      have eq' : t.i ≠ s.j := fun e => T.C.separate u j (by rw [l',h,e])
      rw [flip,ite_eq_right (not_or.mpr ⟨eq,eq'⟩)]
      exact done t ht (by simpa [eq] using hit)
  obtain ⟨V,hV,pV,done⟩ := realize Finset.univ
  refine ⟨V,hV,?_⟩
  have same : T.proj X.A v (X.B.f v V) = T.proj X.A v (B v) := by
    have e := pV.trans (congrFun maps v).symm
    rw [step.sites] at e
    exact e
  funext i
  by_cases away : T.away (v,i)
  · have e : T.proj X.A v (X.B.f v V) i = X.B.f v V i :=
      T.project_outside X.A (fun _ => X.B.f v V) _ away
    rw [← e,same]
    exact T.project_outside X.A B (v,i) away
  obtain ⟨s,hs,eq⟩ := step.site_of_used away
  have l := done s hs (.inl (Finset.mem_univ _))
  rcases eq with rfl | rfl
  · exact l
  have mark := congrFun same s.i
  rw [Layout.Round.proj,ParitySites.simultaneous (T.sites_pairwise X.A v) _ s hs |>.1,
    ParitySites.simultaneous (T.sites_pairwise X.A v) (B v) s hs |>.1,l] at mark
  exact Bool.xor_right_inj.mp (Bool.xor_right_inj.mp mark)

theorem recover_layer (above : Y.Stack Z i) :
    ∃ V, X.Recovered Z V ∧ Y.B.project V = Y.B.project U ∧ Z.B.project V = Z.B.project U := by
  have single := recov.single _ step.fresh_group
  obtain ⟨p,hp,on⟩ := single.exists
  obtain ⟨j,part⟩ := T.mem_fresh.mp hp
  obtain ⟨b,orient⟩ := step.orient_hit (Y.B.project U) (X.B.project U) j
  have maps := step.unwrap_single orient part on single (step.projection U)
  have fixed (v) (s) (hs : s ∈ T.sites X.A v) (yes : Y.B.project U v s.i = true) :
      X.B.project U v s.i = realBits b v s.i := by
    obtain ⟨i,l,_,_⟩ := T.mem_sites X.A hs
    have eq := single.unique ⟨T.fresh_of_left l,yes⟩ ⟨hp,on⟩
    have mem : p ∈ T.groupPart i := by rw [T.group_real l,Finset.mem_singleton]; exact eq.symm
    have e : i = j := by
      by_contra ne
      exact Finset.disjoint_left.mp (T.group_apart i j ne) mem part
    subst i
    have first := orient.start
    rw [l] at first
    exact first.symm
  choose V peak projects using step.orient_original rev recov maps fixed
  have proj : X.B.project V = realBits b := funext projects
  have eq : Y.B.project V = Y.B.project U := by rw [← step.projection,proj,maps]
  obtain ⟨same,rows⟩ := above.same_above eq
  refine ⟨V,⟨peak,?_,?_,?_⟩,eq,same⟩
  · intro a
    rw [proj]
    exact not_ne_iff.mp fun fault => (step.unwrap_faults orient a).1.mp fault (recov.wires a)
  · intro g hg
    rw [proj]
    obtain ⟨s,⟨hs,bit⟩,uniq⟩ := step.center_recovered orient part recov.single on g hg
    have agree (a : Port n m) (ha : a ∈ g) : realBits b a.1 a.2 = b (.inr a) :=
      agrees_old_marks orient _ ⟨g,hg,ha⟩
    exact ⟨s,⟨hs,(agree _ hs).trans bit⟩,fun a h => uniq a ⟨h.1,(agree _ h.1).symm.trans h.2⟩⟩
  intro h hh old
  by_cases later : h ∈ Y.H
  · rw [step.row] at later
    have label : h = T.fresh.image Y.B.frame.lab := by
      rw [step.labels]
      exact (Finset.mem_insert.mp later).resolve_right old
    have unique : ∃! q, q ∈ T.fresh ∧ Y.B.project V q.1 q.2 = true := by rw [eq]; exact single
    rw [label,ones_eq_one]
    exact Y.B.frame.live_one step.fresh_group unique
  exact (rows h hh later).trans (recov.rows h hh later)

end TriangleFree.Search.Position.Step

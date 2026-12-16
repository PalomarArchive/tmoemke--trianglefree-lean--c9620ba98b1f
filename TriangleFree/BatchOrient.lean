-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecovery

@[expose] public section

/-!
At an expiration keep the maximizing family just before the price
step and fix the projection to its current assignment. Other wires
can still be faulty. Each gate needs to switch zero pairs within
that fixed fiber, independently of other gates.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k i : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {U B : Assignment n m}
    {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)

    (top : ∀ v, MaxWord (D v) (Z.paid v) (U v))
    (rev : ∀ v C, MaxWord (D v) (Z.paid v) C → Y.B.f v C = Y.B.project U v →
      ∀ s ∈ T.sites X.A v, Y.B.project U v s.i = false →
        ∃ C', MaxWord (D v) (Z.paid v) C' ∧ X.B.f v C' = flip (X.B.f v C) s.i s.j)

include step top rev

theorem orient_fixed_fiber (maps : T.project X.A B = Y.B.project U)
    (fixed : ∀ v, ∀ s ∈ T.sites X.A v, Y.B.project U v s.i = true →
      X.B.project U v s.i = B v s.i) (v : Fin n) :
    ∃ V, MaxWord (D v) (Z.paid v) V ∧ X.B.f v V = B v := by
  have realize (I : Finset (Fin m)) :
      ∃ V, MaxWord (D v) (Z.paid v) V ∧ Y.B.f v V = Y.B.project U v ∧
        ∀ s ∈ T.sites X.A v, s.i ∈ I ∨ Y.B.project U v s.i = true → X.B.f v V s.i = B v s.i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨_,top v,rfl,fun _ hs h => fixed v _ hs (by simpa using h)⟩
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
      obtain ⟨V',hV',change⟩ := rev v V hV pV s hs off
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

end TriangleFree.Search.Position.Step

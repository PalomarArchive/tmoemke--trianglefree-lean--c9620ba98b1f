-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveUndoMarks

@[expose] public section

/-!
Prescribe every zero-site orientation simultaneously, leaving any
selected sites in their given orientation. A projected value determines
the right bit once the left bit is fixed. Several visits at the same
gate need no independence assumption.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {q : Port n m → ℝ} {A U V : Assignment n m} {c : Port n m → Bool}

include step

theorem orient_gate (act : Active Y.L Y.S Y.G q A c)
    (refs : X.References T Y q) (pos : 0 < q r)
    (peak : ∀ v, MaxWord (X.S v) (X.layer T Y q v) (V v))
    (proj : T.project X.A V = U)
    (B : Assignment n m) (maps : T.project X.A B = U)
    (fixed : ∀ v, ∀ s ∈ T.sites X.A v, U v s.i = true → V v s.i = B v s.i)
    (v : Fin n) : MaxWord (X.S v) (X.layer T Y q v) (B v) := by
  have realize (I : Finset (Fin m)) :
      ∃ Z, MaxWord (X.S v) (X.layer T Y q v) Z ∧ T.proj X.A v Z = U v ∧
        ∀ s ∈ T.sites X.A v, s.i ∈ I ∨ U v s.i = true → Z s.i = B v s.i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨_,peak v,congrFun proj v,fun _ hs h => fixed v _ hs (by simpa using h)⟩
    | @insert i I _ ih =>
      obtain ⟨Z,hZ,pZ,done⟩ := ih
      by_cases good : ∀ s ∈ T.sites X.A v, s.i = i → Z s.i = B v s.i
      · refine ⟨_,hZ,pZ,fun t ht h => ?_⟩
        rcases h with mem | yes
        · rcases Finset.mem_insert.mp mem with e | e
          · exact good _ ht e
          exact done _ ht (.inl e)
        exact done _ ht (.inr yes)
      push Not at good
      obtain ⟨s,hs,rfl,ne⟩ := good
      have off : T.proj X.A v Z s.i = false := by
        rw [pZ]
        exact Bool.eq_false_iff.mpr fun h => ne (done _ hs (.inr h))
      obtain ⟨j,l,h,_⟩ := T.mem_sites X.A hs
      have same := (Y.L.legal_iff.mp act.funds.legal).1 _ step.fresh_group
        _ (T.fresh_of_left l) _ step.root
      have turn := step.layer_turn act refs hs (by rwa [same]) hZ off
      refine ⟨_,turn.2,(ParitySites.flip_at (T.sites_pairwise X.A v) hs _).trans pZ,
        fun t ht hit => ?_⟩
      by_cases eq : t.i = s.i
      · rw [eq]
        simp only [flip,true_or,↓reduceIte]
        exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ ne
      obtain ⟨u,l',_⟩ := T.mem_sites X.A ht
      have eq' : t.i ≠ s.j := fun e => T.C.separate u j (by rw [l',h,e])
      rw [flip,ite_eq_right (not_or.mpr ⟨eq,eq'⟩)]
      exact done t ht (by simpa [eq] using hit)
  obtain ⟨Z,hZ,pZ,done⟩ := realize Finset.univ
  suffices Z = B v by rwa [← this]
  have same : T.proj X.A v Z = T.proj X.A v (B v) := pZ.trans (congrFun maps v).symm
  funext i
  by_cases away : T.away (v,i)
  · have e : T.proj X.A v Z i = Z i := T.project_outside X.A (fun _ => Z) _ away
    rw [← e,same]
    exact T.project_outside X.A B (v,i) away
  obtain ⟨s,hs,eq⟩ := step.site_of_used away
  have l := done s hs (.inl (Finset.mem_univ _))
  rcases eq with rfl | rfl
  · exact l
  have mark := congrFun same s.i
  rw [Layout.Round.proj,ParitySites.simultaneous (T.sites_pairwise X.A v) Z s hs |>.1,
    ParitySites.simultaneous (T.sites_pairwise X.A v) (B v) s hs |>.1,l] at mark
  exact Bool.xor_right_inj.mp (Bool.xor_right_inj.mp mark)

end TriangleFree.Search.Position.Step

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpCorrect
public import TriangleFree.Existence

@[expose] public section

namespace TriangleFree
/-- The optimization interface leaves unbounded LPs unspecified.
The feasibility interface covers arbitrary rational LPs. -/
structure Oracle where
  max : ∀ {p r}, Lp p r → Option ℚ
  check : ∀ {p r}, Lp p r → Bool

structure Oracle.Sound (o : Oracle) : Prop where
  max : ∀ {p r} (A : Lp p r), (∃ v, A.Answers v) → A.Answers (o.max A)
  check : ∀ {p r} (A : Lp p r), o.check A = true ↔ A.Feasible

/-- Consistency of the interface. This proof supplies no runtime claim. -/
theorem Oracle.exists_sound : ∃ o : Oracle, o.Sound := by
  classical
  refine ⟨⟨fun A => if h : ∃ v, A.Answers v then h.choose else none,
    fun A => decide A.Feasible⟩, ?_, ?_⟩
  · intro p r A h
    simpa only [dite_eq_left h] using h.choose_spec
  intro p r A
  exact decide_eq_true_iff

namespace Graph
variable {n m d r : ℕ} (G : Graph n m)

/-- Although auxiliary variables may be unbounded, the normalized
objective has a maximum whenever the section is nonempty. -/
theorem normal_answer_exists (M : Word m) (L : Lift m d r) (w : Vec m)
    {S : Finset (Word m)} (hx : Exact S M (G.cone M L)) :
    ∃ v, (G.normalLP M L w).Answers v := by
  obtain ⟨_ | ⟨v,ask⟩,h⟩ := exists_correct hx w
  · exact ⟨none, fun feasible => h ((G.normal_feasible M L w).mp feasible)⟩
  exact ⟨some v,(G.normal_answers M L w v).mpr ⟨h.1,h.2.1⟩⟩

def oracleReply (o : Oracle) (M : Word m) (L : Lift m d r) (w : Vec m) : Reply m :=
  (o.max (G.normalLP M L w)).map fun v =>
    (v, fun Z => o.check (G.faceLP M L w v Z))

theorem oracleReply_correct (o : Oracle) (M : Word m) (L : Lift m d r) (w : Vec m)
    {S : Finset (Word m)} (hx : Exact S M (G.cone M L)) (ok : o.Sound) :
    Correct M (G.cone M L) w (G.oracleReply o M L w) :=
  G.lp_correct M L w (ok.max _ (G.normal_answer_exists M L w hx))
    (fun v Z => o.check (G.faceLP M L w v Z)) (fun _ _ _ _ => ok.check _)

end Graph
end TriangleFree

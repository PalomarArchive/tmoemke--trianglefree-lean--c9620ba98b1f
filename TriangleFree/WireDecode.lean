-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireAssembly

@[expose] public section

namespace TriangleFree.Forest.Stage
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {X : Word A.edges} {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}

/-- Decoding the complete panel recovers a genuine terminal solution.
The earlier occupancy c₀ may be arbitrary and the two identities hold
even when the total load would exceed a capacity. -/
theorem Assembly.decode (h : Assembly A B r rep X c D Z L) (c₀ : A.choices)
    {Y : D.State} (hy : D.Valid Y) :
    ∃ x : Word B.edges × B.choices, B.graph.Avoids B.model.T x.1 ∧
      (∀ i, B.graph.degree x.1 i + B.model.O.load x.2 i = D.load Y i + A.model.O.load c₀ i) ∧
      B.model.pay x = D.score Y + A.model.O.score c₀ := by
  induction h with
  | stop A X c _ _ sep _ _ =>
    obtain ⟨W,avoid,load,score⟩ := separated_write (G := A.graph) (w := A.model.w) sep hy
    refine ⟨(W,c₀),avoid,fun i => ?_,?_⟩
    · exact congrArg (· + A.model.O.load c₀ i) (load i).symm
    exact congrArg (· + A.model.O.score c₀) score.symm
  | @more A B S T a b d own k r H edge page R l ev C rep X c _ _ J U _ y _ D Z L _ ih =>
    obtain ⟨U',Z',rfl⟩ := J.panel.unpair D Y
    obtain ⟨hu,hz⟩ := (J.panel.pair_valid D U' Z').mp hy
    obtain ⟨w,load,score,_⟩ := J.decode_use hu
    obtain ⟨x,avoid,loads,pay⟩ := ih (c₀,w) hz
    refine ⟨x,avoid,fun i => ?_,?_⟩
    · rw [loads,J.panel.pair_load,load]
      change D.load Z' i + (A.model.O.load c₀ i + (A.model.books T own a b).load w i) = _
      ac_rfl
    rw [pay,J.panel.pair_score,score]
    change D.score Z' + (A.model.O.score c₀ + (A.model.books T own a b).score w) = _
    ac_rfl

theorem Assembly.upper (h : Assembly A B r rep X c D Z L) (c₀ : A.choices)
    {Y : D.State} (hy : D.Valid Y) (cap : ∀ i, D.load Y i + A.model.O.load c₀ i ≤ 2) :
    D.score Y + A.model.O.score c₀ ≤ A.model.opt 0 := by
  obtain ⟨x,avoid,load,pay⟩ := h.decode c₀ hy
  rw [← pay,← rep.optimal]
  apply B.model.pay_le
  refine ⟨avoid,fun i => ?_⟩
  change B.graph.degree x.1 i + B.model.O.load x.2 i + 0 ≤ 2
  rw [load,add_zero]
  exact cap i

/-- All ties can be represented on one fixed network. The internal
maximizers need not be unique. -/
theorem Assembly.lift (h : Assembly A B r rep X c D Z L)
    {W : Word A.edges} (cap : ∀ i, A.graph.degree W i ≤ 2) (avoid : A.graph.Avoids A.model.T W) :
    ∃ Y : D.State, D.Valid Y ∧ (∀ i, D.load Y i = A.graph.degree W i) ∧
      value A.model.w W ≤ D.score Y := by
  induction h with
  | stop A _ _ _ _ sep _ _ =>
    obtain ⟨Y,valid,loads,eq⟩ := separated_read A.model.w sep avoid
    exact ⟨Y,valid,loads,eq.ge⟩
  | @more A B S T a b d own k r H edge page R l ev C rep X c hx px J U _ y _ D Z L _ ih =>
    obtain ⟨V,read⟩ := J.read R l ev cap (fun K hK => avoid K hK.1)
    have tight (i) : H.degree (W ∘ edge) i ≤ 2 := by
      have le := cap i
      rw [← read.cut_load C] at le
      exact (le_add_of_nonneg_left (J.panel.load_nonneg V i)).trans le
    have ok : H.Avoids (A.model.residual page) (W ∘ edge) := by
      intro L hl
      exact (R.replace l ev C).avoids (x := (W,c)) hl
        (avoid _ ((R.replace l ev C).retained L hl))
    obtain ⟨Y,valid,load,score⟩ := ih tight ok
    refine ⟨J.panel.pair D V Y,(J.panel.pair_valid D V Y).mpr ⟨read.valid,valid⟩,fun i => ?_,?_⟩
    · rw [J.panel.pair_load,load]
      exact read.cut_load C i
    rw [C.value,J.panel.pair_score,add_comm]
    exact add_le_add read.score score

end TriangleFree.Forest.Stage

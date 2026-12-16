-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedRead

@[expose] public section

namespace TriangleFree
theorem Lp.Answers.unique {p r : ℕ} {A : Lp p r} {u v : Option ℚ}
    (hu : A.Answers u) (hv : A.Answers v) : u = v := by
  cases u <;> cases v
  · rfl
  · obtain ⟨_,Y,hy,_⟩ := hv
    exact (hu ⟨Y,hy⟩).elim
  · obtain ⟨_,Y,hy,_⟩ := hu
    exact (hv ⟨Y,hy⟩).elim
  obtain ⟨bu,X,hx,ex⟩ := hu
  obtain ⟨bv,Y,hy,ey⟩ := hv
  exact congrArg some (le_antisymm (ex ▸ bv X hx) (ey ▸ bu Y hy))

namespace Graph
variable {n m d r : ℕ} (G : Graph n m) (L : Word m → Lift m d r)
  (w : Vec m) (a b : Oracle)

/-- Agreement on one run's trace suffices for identical outputs and traces.
No validity or exactness assumption is used, even on visited incumbents. -/
theorem replay_of_agree (M : Word m) (k : ℕ)
    (h : ∀ c ∈ (Counted.optimize (fun X => G.oracleReply a X (L X) w) M k).2,
      G.AgreeOnCall L w a b c) :
    Counted.optimize (fun X => G.oracleReply a X (L X) w) M k =
    Counted.optimize (fun X => G.oracleReply b X (L X) w) M k := by
  simp only [Counted.optimize,List.mem_reverse] at h
  have eq := (Counted.untilFixed_read _ _ _ (G.read_update L w a b) _ _ _ h).2
  simp only [Counted.optimize,eq]

def AnsweredCall : Counted.Call m → Prop
  | .sectionLP M =>
      let A := G.normalLP M (L M) w
      A.Answers (a.max A)
  | .faceLP M v Z =>
      let A := G.faceLP M (L M) w v Z
      a.check A = true ↔ A.Feasible

/-- An oracle need only give valid replies to the LPs it actually sees.
The run then coincides with every globally sound oracle's run. -/
theorem replay (M : Word m) (k : ℕ)
    (h : ∀ c ∈ (Counted.optimize (fun X => G.oracleReply a X (L X) w) M k).2,
      G.AnsweredCall L w a c) (ok : b.Sound) :
    Counted.optimize (fun X => G.oracleReply a X (L X) w) M k =
    Counted.optimize (fun X => G.oracleReply b X (L X) w) M k := by
  apply G.replay_of_agree
  intro c hc
  have ans := h c hc
  cases c with
  | sectionLP X =>
    exact Lp.Answers.unique ans (ok.max _ ⟨_,ans⟩)
  | faceLP X v Z =>
    exact Bool.eq_iff_iff.mpr (ans.trans (ok.check _).symm)

end Graph
end TriangleFree

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertPull
public import TriangleFree.CertSwapFree

@[expose] public section

/-!
The trimmed exterior price before two adjacent independent rounds
agrees with the frozen price at each visit of either round. The
first row must survive the second round so that no inherited charge
can be frozen twice.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open scoped Classical

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j}
    {r s : Port n m} {u : Port n m → ℝ} {B : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u B c} {L : Fin n → List (ParitySite m)}

private theorem Step.trim_used (step : X.Step T Y r)
    (sep : ∀ v, ∀ b ∈ L v, ∀ t ∈ T.sites X.A v, b.Apart t)
    (q : Port n m → ℝ) (a : Port n m) (used : ¬T.away a) : trim L q a = q a := by
  rcases a with ⟨v,i⟩
  obtain ⟨t,ht,hit⟩ := step.site_of_used used
  refine trim_away (fun b hb => ?_) q
  obtain ⟨ii,ij,ji,jj⟩ := sep v b hb t ht
  rcases hit with rfl | rfl
  · exact ⟨ii.symm,ji.symm⟩
  exact ⟨ij.symm,jj.symm⟩

theorem Step.at_pair (first : X.Step T Y r) (next : (Y.refresh act).Step S Z s)
    (stay : T.fresh ∈ S.untouched) (apart : ∀ a, ¬S.away a → T.away a)
    (pair : ∀ v, (L v ++ T.sites X.A v ++ S.sites B v).Pairwise ParitySite.Apart)
    (q : Port n m → ℝ) :
    (∀ a, ¬T.away a → trim L (X.before T Y ((Y.refresh act).before S Z q)) a =
      (X.p - Y.p) a) ∧
    (∀ a, ¬S.away a → trim L (X.before T Y ((Y.refresh act).before S Z q)) a =
      (u - Z.p) a) := by
  have sepT (v) : ∀ b ∈ L v, ∀ t ∈ T.sites X.A v, b.Apart t :=
    (List.pairwise_append.mp (List.pairwise_append.mp (pair v)).1).2.2
  have sepS (v) : ∀ b ∈ L v, ∀ t ∈ S.sites B v, b.Apart t :=
    fun b hb => (List.pairwise_append.mp (pair v)).2.2 b (List.mem_append_left _ hb)
  constructor
  · intro a used
    rw [first.trim_used sepT _ a used,before,Pi.add_apply,ite_eq_right used,add_zero]
  intro a used
  have clear := (T.clear_either S first.pos first.layout stay apart a).resolve_right
    (fun h => used h.1)
  rw [next.trim_used sepS _ a used]
  simp only [before,Pi.add_apply,ite_eq_left clear.1,first.prices.uncharged a clear,
    zero_add,refresh]
  change (u - Z.p) a + (if S.away a then q a else 0) = (u - Z.p) a
  rw [ite_eq_right used,add_zero]

end TriangleFree.Search.Cut

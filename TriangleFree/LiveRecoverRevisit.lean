-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverFollow

@[expose] public section

/-!
A failed gate reversal forces a second round through the same gate.
The two visits can be separated by any number of paid contractions,
absorptions, tight switches and price segments.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z U V : Position W D K} {v : Fin n} {q : Port n m → ℝ}
    {T : X.L.Round j} {r : Port n m}

/-- A live maximizing gate word in the prescribed fiber lacks the
opposite orientation of a particular unselected visit. -/
def BlockedAt (X : Position W D K) (T : X.L.Round j) (Y Z : Position W D K)
    (v : Fin n) : Prop :=
  ∃ A, Y.Recovered Z A ∧ ∃ B, MaxWord (D v) (Z.paid v) B ∧
    Y.B.f v B = Y.B.project A v ∧ ∃ s ∈ T.sites X.A v,
    Y.B.project A v s.i = false ∧
    ∀ B', MaxWord (D v) (Z.paid v) B' → X.B.f v B' ≠ flip (X.B.f v B) s.i s.j

/-- A paid continuation containing a real visit to v. -/
def Revisits (U Z : Position W D K) (v : Fin n) : Prop :=
  ∃ (A B C : Position W D K) (j : ℕ) (R : A.L.Round j) (a : Port n m) (l : ℕ),
    U.PaidPath A ∧ A.Step R B a ∧ B.Trace C l ∧ 0 < l ∧ C.Positive ∧ C.PaidPath Z ∧
      ∃ s, s ∈ R.sites A.A v

theorem Revisits.append (vis : U.Revisits V v) (tail : V.PaidPath Z) : U.Revisits Z v := by
  obtain ⟨A,B,C,j,R,a,l,old,step,tr,pos,live,last,hit⟩ := vis
  exact ⟨A,B,C,j,R,a,l,old,step,tr,pos,live,last.chain tail,hit⟩

theorem GateLayer.follow (lay : X.GateLayer T Y U v q) (step : X.Step T Y r)
    (hist : U.PaidPath Z) : (∃ p, X.GateLayer T Y Z v p) ∨ U.Revisits Z v := by
  induction hist with
  | start => exact .inl ⟨q,lay⟩
  | switch prev act ih =>
    rcases ih with ⟨p,hp⟩ | vis
    · exact .inl ⟨p,hp.switch act⟩
    exact .inr (vis.append (.switch (.start prev.positive prev.witnessed) act))
  | move prev tr pos ih =>
    rcases ih with ⟨p,hp⟩ | vis
    · exact .inl (hp.trace step tr (fun _ => pos))
    exact .inr (vis.append (.move (.start prev.positive prev.witnessed) tr pos))
  | @insert A B C i l R a prev next tr pos ih =>
    rcases ih with ⟨p,hp⟩ | vis
    · by_cases none : ∀ b, R.away (v,b)
      · exact .inl ((hp.insert next none).trace step tr (fun _ => pos))
      obtain ⟨b,hb⟩ := not_forall.mp none
      obtain ⟨s,hs,_⟩ := next.site_of_used hb
      have ne : 0 < l := by
        by_contra! h
        obtain rfl := tr.zero (Nat.eq_zero_of_le_zero h)
        exact (pos a ⟨_,next.fresh_group,next.root⟩).ne (next.prices.fresh _ next.root).symm
      exact .inr ⟨A,B,C,i,R,a,l,prev,next,tr,ne,pos,
        .start pos (tr.witnessed (next.witnessed prev.witnessed)),s,hs⟩
    exact .inr (vis.append (.insert (.start prev.positive prev.witnessed) next tr pos))

theorem BlockedAt.revisit (blk : X.BlockedAt T Y Z v) (step : X.Step T Y r)
    (tr : Y.Trace U k) (pos : U.Positive) (hist : U.PaidPath Z) : U.Revisits Z v := by
  obtain ⟨q,lay⟩ := GateLayer.start step tr.suffix pos v
  refine (lay.follow step hist).resolve_left ?_
  rintro ⟨p,hp⟩
  obtain ⟨A,_,B,top,eq,s,hs,zero,bad⟩ := blk
  obtain ⟨B',best,flipEq⟩ := hp.flip_at step hs top (by rw [eq,zero])
  exact bad B' best flipEq

theorem Step.revisit (step : X.Step T Y r) (tr : Y.Trace U k) (pos : U.Positive)
    (hist : U.PaidPath Z) (bad : ¬ X.Reversible T Y Z) :
    ∃ v, X.BlockedAt T Y Z v ∧ U.Revisits Z v := by
  unfold Reversible at bad
  push Not at bad
  obtain ⟨A,hA,v,rest⟩ := bad
  have blk : X.BlockedAt T Y Z v := ⟨A,hA,rest⟩
  exact ⟨v,blk,blk.revisit step tr pos hist⟩

end TriangleFree.Search.Position

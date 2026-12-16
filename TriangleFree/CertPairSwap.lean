-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertPairs
public import TriangleFree.CertSwapFree

@[expose] public section

/-!
For two adjacent steps in a tied block, the cut before the two
steps includes the linear terms of both. Keep just the terms on
the desired pair. When reversing the order, move all terms off
the first projected sites through that projection. The resulting
equal-score pairs are precisely those needed by the two insertions.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual TriangleFree.ParitySites

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X₀ X Y Z : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j}
    {r s : Port n m} {u p q : Port n m → ℝ} {B : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u B c} {R : Fin n → List (ParitySite m)}

def ZeroAfter (L : Fin n → List (ParitySite m)) (D : Domain n m) (F : Table n m ℝ)
    (R : Fin n → List (ParitySite m)) : Prop :=
  ∀ v, ∀ t ∈ L v, ∃ U ∈ (D v).image (project (R v)), t.project U t.i = false ∧
    flip U t.i t.j ∈ (D v).image (project (R v)) ∧
    score (R v) (D v) (F v) (flip U t.i t.j) = score (R v) (D v) (F v) U

theorem ZeroAfter.transfer {L : Layout (Port n m)} {A : Assignment n m} {V : L.Round k}
    {E : Domain n m} {F G : Table n m ℝ}
    (pairs : ZeroAfter (V.sites A) D F R)
    (dom : ∀ v, E v = (D v).image (project (R v)))
    (fiber : ∀ v, FiberMax (D v) (F v) (project (R v)) (shift G q v))
    (agree : ∀ a, ¬V.away a → q a = p a) :
    V.ZeroPair A E (shift G p) := by
  intro v t ht
  obtain ⟨U,hu,off,mem,tie⟩ := pairs v t ht
  rw [dom]
  refine ⟨U,hu,?_,mem,?_⟩
  · rw [Layout.Round.proj,(simultaneous (V.sites_pairwise A v) _ _ ht).1,← t.mark]
    exact off
  have eq := (fiber v).unique (ParitySites.fiber (R v) (D v) (F v)) (fun _ _ => rfl)
  have matched : shift G q v (flip U t.i t.j) = shift G q v U :=
    (eq _ mem).trans (tie.trans (eq _ hu).symm)
  obtain ⟨i,l,h,_⟩ := V.mem_sites A ht
  have diff : priceScore (q-p) v (flip U t.i t.j) = priceScore (q-p) v U := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hit : a = t.i ∨ a = t.j
    · have used : ¬V.away (v,a) := by
        intro free
        rcases hit with rfl | rfl
        · exact (free i).1 l.symm
        exact (free i).2 h.symm
      rw [Pi.sub_apply,agree _ used,sub_self,zero_mul,zero_mul]
    rw [flip,ite_eq_right hit]
  have prices : shift G q = shift (shift G p) (q-p) := by
    rw [shift_add,add_sub_cancel]
  rw [prices] at matched
  change shift G p v (flip U t.i t.j) + priceScore (q-p) v (flip U t.i t.j) =
    shift G p v U + priceScore (q-p) v U at matched
  rw [diff] at matched
  exact add_right_cancel matched

theorem Step.pair_swap (_first : X.Step T Y r) (next : (Y.refresh act).Step S Z s)
    (sep : ∀ a, T.Clear a ∨ S.Clear a)
    (dom : ∀ v, X.S v = (X₀.S v).image (project (R v)))
    (fiber : ∀ v, FiberMax (X₀.S v) (shift X₀.G p v) (project (R v)) (shift X.G q v))
    (atT : ∀ a, ¬T.away a → q a = (X.p - Y.p) a)
    (atS : ∀ a, ¬S.away a → q a = (u - Z.p) a)
    (pairS : ZeroAfter (S.sites B) X₀.S (shift X₀.G p) R)
    (pairT : ZeroAfter (T.sites X.A) X₀.S (shift X₀.G p) (fun v => R v ++ S.sites B v)) :
    S.ZeroPair B X.S (shift X.G (u-Z.p)) ∧
    T.ZeroPair X.A (S.dom B X.S) (shift (S.score B X.S (shift X.G (u-Z.p))) (X.p-Y.p)) := by
  refine ⟨pairS.transfer dom fiber atS,?_⟩
  let d := q - (u - Z.p)
  have hide (a) (ha : ¬S.away a) : d a = 0 := sub_eq_zero.mpr (atS a ha)
  have keep (a) (ha : ¬T.away a) : d a = (X.p - Y.p) a := by
    have away := (sep a).resolve_left (fun h => ha h.1)
    have zero : (u-Z.p) a = 0 := next.prices.uncharged _ away
    rw [show d a = q a - (u-Z.p) a by rfl,zero,sub_zero,atT a ha]
  have compose (v) : project (R v ++ S.sites B v) = S.proj B v ∘ project (R v) :=
    (Position.GateTrack.append_blocks (R v) (S.sites B v) id (Position.GateTrack.empty m)).1
  refine pairT.transfer ?_ ?_ keep
  · intro v
    rw [Layout.Round.dom,dom,Finset.image_image,compose]
  intro v
  have after := S.freeze_score B X.S X.G q d hide v
  have eq : q - d = u - Z.p := sub_sub_cancel _ _
  rw [eq,dom] at after
  rw [compose]
  exact (fiber v).comp after

end TriangleFree.Search.Cut

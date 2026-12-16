-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapFree
public import TriangleFree.LocalCommute

@[expose] public section

/-!
Testing the two disjoint cycles in either order gives the same
labels, the same rows, and the same maps on all original words.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

variable {n m k j : ℕ} {L M : Layout (Port n m)}
    {T : L.Round k} {S : M.Round j}
    (sep : ∀ p, T.Clear p ∨ S.Clear p)
    (lab : Port n m → Test n m) (b c : Port n m ⊕ Port n m → Bool)

include sep

theorem renew_trace {p} (used : ¬S.away p) :
    S.renew (T.renew lab b) c p = S.renew lab c p := by
  have free (a) (h : ¬ S.away a) : T.away a :=
    ((sep a).resolve_right (fun off => h off.1)).1
  by_cases left : ∃ i, S.C.left i = .inl p
  · obtain ⟨i,hi⟩ := left
    rw [S.renew_left _ _ hi,S.renew_left _ _ hi]
    have right : ∃ q, S.C.right i = .inl q := by
      cases v : S.visit i with
      | none =>
        obtain ⟨_,q,_,eq⟩ := S.real i v
        exact ⟨q,eq⟩
      | some g =>
        obtain ⟨_,_,_,_,_,eq,_⟩ := S.center i g v
        rw [hi] at eq
        contradiction
    obtain ⟨q,hq⟩ := right
    have touched : ¬S.away q := fun h => (h i).2 hq.symm
    simp only [merged,hi,hq,label,Sum.elim_inl,T.renew_away _ _ (free _ used),
      T.renew_away _ _ (free _ touched)]
  rw [renew,dite_eq_right left,T.renew_away _ _ (free _ used),renew,dite_eq_right left]

theorem renew_row :
    S.fresh.image (S.renew (T.renew lab b) c) = S.fresh.image (S.renew lab c) := by
  refine Finset.image_congr fun p hp => ?_
  by_cases used : S.away p
  · have off := ((sep p).resolve_right fun h => h.2 hp).1
    rw [S.renew_away _ _ used,S.renew_away _ _ used,T.renew_away _ _ off]
  exact renew_trace sep lab b c used

theorem renew_commute :
    S.renew (T.renew lab b) c = T.renew (S.renew lab c) b := by
  funext p
  by_cases a : S.away p
  · rw [S.renew_away _ _ a]
    by_cases t : T.away p
    · rw [T.renew_away _ _ t,T.renew_away _ _ t,S.renew_away _ _ a]
    exact (renew_trace (T := S) (S := T) (fun p => (sep p).symm) lab c b t).symm
  rw [renew_trace sep lab b c a,T.renew_away _ _ ((sep p).resolve_right (fun h => a h.1)).1]

theorem sep_visits (A B : Assignment n m) (v) (s) (hs : s ∈ T.sites A v)
    (t) (ht : t ∈ S.sites B v) : s.Apart t := by
  obtain ⟨i,hl,hr,_⟩ := T.mem_sites A hs
  obtain ⟨j,kl,kr,_⟩ := S.mem_sites B ht
  have off (a : Fin m) (h : ¬T.away (v,a)) : a ≠ t.i ∧ a ≠ t.j := by
    obtain ⟨l,r⟩ := ((sep (v,a)).resolve_left (fun e => h e.1)).1 j
    rw [kl] at l
    rw [kr] at r
    exact ⟨fun e => l (by rw [e]),fun e => r (by rw [e])⟩
  obtain ⟨x,y⟩ := off s.i fun h => (h i).1 hl.symm
  exact ⟨x,y,off s.j fun h => (h i).2 hr.symm⟩

theorem map_commute (A B : Assignment n m) (f : MapAt n m) :
    S.mapped B (T.mapped A f) = T.mapped A (S.mapped B f) := by
  funext v
  exact (Position.GateTrack.commute_blocks (sep_visits sep A B v) (f v)
    (Position.GateTrack.empty m)).1

theorem price_disjoint (A : Assignment n m) (q : Port n m → ℝ)
    (zero : ∀ x, S.Clear x → q x = 0) (v : Fin n) (U : Word m) :
    priceScore q v (T.proj A v U) = priceScore q v U :=
  T.price_outside A q (fun p no => zero p ((sep p).resolve_left (fun h => no h.1))) v U

end TriangleFree.Search.Layout.Round

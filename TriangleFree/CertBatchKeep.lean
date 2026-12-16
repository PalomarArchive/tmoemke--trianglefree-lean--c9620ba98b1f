-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeGate

@[expose] public section

/-!
A row present at a cut and active at a later cut has the very same
ports and labels throughout. Conversely, loss of a group identifies
a contraction in the intervening stack that absorbed it while its
original labels were still in place.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {π : Fin n → Finset (GateKey m)}
    {T : X.L.Round k} {r : Port n m} {g : Finset (Port n m)} {R : Family n m}

theorem Step.untouched_of_old (step : X.Step T Y r) (active : g ∈ Y.L.groups)
    (old : g.image Y.B.frame.lab ∈ X.H) : g ∈ T.untouched := by
  rw [step.layout] at active
  refine ((T.mem_next step.pos).mp active).resolve_left ?_
  intro eq
  rw [eq,step.labels] at old
  exact step.new old

theorem Step.stable_label (step : X.Step T Y r) (stay : g ∈ T.untouched)
    (p) (hp : p ∈ g) : X.B.frame.lab p = Y.B.frame.lab p := by
  rw [step.labels]
  exact (T.renew_away _ _ (T.untouched_away stay hp)).symm

theorem GateStack.keep_row (path : X.GateStack π Z) (hg : g ∈ X.L.groups) :
    g.image X.B.frame.lab ∈ Z.H := path.subset (X.B.frame.old g hg)

theorem GateStack.keep_ports (path : X.GateStack π Z) (active : g ∈ Z.L.groups)
    (old : g.image Z.B.frame.lab ∈ X.H) :
    g ∈ X.L.groups ∧ ∀ p ∈ g, X.B.frame.lab p = Z.B.frame.lab p := by
  induction path with
  | start => exact ⟨active,fun _ _ => rfl⟩
  | move _ _ ih => exact ih active old
  | @push k Y Z T r prev step _ ih =>
    have stay := step.untouched_of_old active (prev.subset old)
    have earlier : g.image Y.B.frame.lab ∈ X.H := by
      rw [Finset.image_congr (step.stable_label stay)]
      exact old
    obtain ⟨hg,same⟩ := ih (T.mem_untouched.mp stay).1 earlier
    exact ⟨hg,fun p hp => (same _ hp).trans (step.stable_label stay p hp)⟩

theorem GateStack.keep_label (path : X.GateStack π Z) (active : g ∈ Z.L.groups)
    (old : g.image Z.B.frame.lab ∈ X.H) :
    g ∈ X.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab := by
  obtain ⟨hg,same⟩ := path.keep_ports active old
  exact ⟨hg,Finset.image_congr same⟩

theorem GateStack.keep_view (path : X.GateStack π Z) (active : g ∈ Z.L.groups)
    (old : g.image Z.B.frame.lab ∈ X.H) (p) (hp : p ∈ g) (U : Word m) :
    X.B.f p.1 U p.2 = Z.B.f p.1 U p.2 := by
  obtain ⟨hg,same⟩ := path.keep_ports active old
  have eq := X.B.frame.reads p (X.L.live_mark hg hp) U
  rw [same _ hp,Z.B.frame.reads p (Z.L.live_mark active hp) U] at eq
  exact (by decide : ∀ a b : Bool, (if b then (1:ZMod 2) else 0) =
    (if a then 1 else 0) → a = b) _ _ eq

def AbsorbsOnly (X : Cut W D K) (π : Fin n → Finset (GateKey m))
    (Z : Cut W D K) (R : Family n m) : Prop :=
  ∀ (U V : Cut W D K) (j : ℕ) (T : U.L.Round j) (r : Port n m),
    X.GateStack π U → U.Step T V r →
    (∀ v, ∀ s ∈ T.sites U.A v, U.gateKey V v s ∈ π v) → V.GateStack π Z →
    ∀ g ∈ U.L.groups, g ∉ T.untouched → g.image U.B.frame.lab ∈ R

theorem GateStack.lost_label (path : X.GateStack π Z) (active : g ∈ X.L.groups)
    (lost : ¬(g ∈ Z.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab)) :
    ∃ (U V : Cut W D K) (j : ℕ) (T : U.L.Round j) (r : Port n m),
      X.GateStack π U ∧ U.Step T V r ∧
      (∀ v, ∀ s ∈ T.sites U.A v, U.gateKey V v s ∈ π v) ∧ V.GateStack π Z ∧
      g ∈ U.L.groups ∧ g ∉ T.untouched ∧ g.image X.B.frame.lab = g.image U.B.frame.lab := by
  induction path with
  | start => exact (lost ⟨active,rfl⟩).elim
  | move _ act ih =>
    obtain ⟨U,V,j,T,r,prev,step,keys,tail,rest⟩ := ih lost
    exact ⟨U,V,j,T,r,prev,step,keys,.move tail act,rest⟩
  | @push j U V T r prev step keys ih =>
    by_cases ok : g ∈ U.L.groups ∧ g.image X.B.frame.lab = g.image U.B.frame.lab
    · refine ⟨U,V,j,T,r,prev,step,keys,.start,ok.1,fun stay => ?_,ok.2⟩
      exact lost ⟨step.untouched_group stay,ok.2.trans (Finset.image_congr (step.stable_label stay))⟩
    obtain ⟨A,B,l,S,q,pre,old,sites,post,rest⟩ := ih ok
    exact ⟨A,B,l,S,q,pre,old,sites,.push post step keys,rest⟩

theorem GateStack.retain_label (path : X.GateStack π Z) (limit : X.AbsorbsOnly π Z R)
    (active : g ∈ X.L.groups) (out : g.image X.B.frame.lab ∉ R) :
    g ∈ Z.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab := by
  by_contra lost
  obtain ⟨U,V,j,T,r,prev,step,keys,tail,mem,absorb,eq⟩ := path.lost_label active lost
  exact out (eq.symm ▸ limit U V j T r prev step keys tail g mem absorb)

end TriangleFree.Search.Cut

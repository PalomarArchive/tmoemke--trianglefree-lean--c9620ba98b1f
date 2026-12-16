-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverTail

@[expose] public section

/-!
While a later round does not visit a particular gate, all changes at
that gate act linearly on the outputs of the previous round. Some of
the fee at the gate may now be frozen in an absorbed center.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {v : Fin n} {q : Port n m → ℝ}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}

/-- A representation with the two inputs of every real passage of T
at v exposed. The additional price on a surviving output consists of
a live fee and a nonnegative amount frozen in subsequent rounds. -/
structure GateLayer (X : Position W D K) (T : X.L.Round k) (Y V : Position W D K)
    (v : Fin n) (q : Port n m → ℝ) : Prop where
  same : V.B.f v = Y.B.f v
  fiber : FiberMax (D v) (V.paid v) (X.B.f v) (X.layer T Y q v)
  marks : ∃ g ∈ V.L.groups, ∀ s ∈ T.sites X.A v, (v,s.i) ∈ g
  paid : ∀ s ∈ T.sites X.A v, 0 < q (v,s.i) ∧ V.p (v,s.i) ≤ q (v,s.i)
  equal : ∀ s ∈ T.sites X.A v, ∀ t ∈ T.sites X.A v, q (v,s.i) = q (v,t.i)
  refs : ∀ s ∈ T.sites X.A v, ∃ U, MaxWord (X.S v) (X.layer T Y q v) U ∧
    T.proj X.A v U s.i = false ∧ Turn (X.S v) (X.layer T Y q v) U s.i s.j

namespace GateLayer

theorem start (step : X.Step T Y r) (suff : Y.Suffix V) (pos : V.Positive) (v : Fin n) :
    ∃ q, X.GateLayer T Y V v q := by
  obtain ⟨q,A,c,act,rfl,path⟩ := suff
  have mark (s) (hs : s ∈ T.sites X.A v) : (v,s.i) ∈ T.fresh := by
    obtain ⟨_,hl,_⟩ := T.mem_sites X.A hs
    exact T.fresh_of_left hl
  exact ⟨q,rfl,step.fiber_before act v,⟨_,step.fresh_group,mark⟩,
    fun _ hs => ⟨pos _ (step.site_mark hs),le_rfl⟩,
    fun s hs t ht => (Y.L.legal_iff.mp act.funds.legal).1 _ step.fresh_group _
      (mark s hs) _ (mark t ht),step.references_path path v⟩

variable (lay : X.GateLayer T Y V v q) (step : X.Step T Y r)
include lay

theorem old_top {B : Word m} (top : MaxWord (D v) (V.paid v) B) :
    MaxWord (X.S v) (X.layer T Y q v) (X.B.f v B) := by
  rw [X.B.dom]
  exact (lay.fiber.tight top).1

include step

theorem now_top {B : Word m} (top : MaxWord (X.S v) (X.layer T Y q v) B) :
    MaxWord (V.S v) (V.current v) (T.proj X.A v B) := by
  rw [X.B.dom] at top
  obtain ⟨U,hu,rfl,_⟩ := lay.fiber.lift top
  have h := ((V.payment.fiber v).tight hu).1
  rw [← V.B.dom,lay.same,step.sites] at h
  exact h

theorem turn (hs : s ∈ T.sites X.A v) {B : Word m}
    (top : MaxWord (X.S v) (X.layer T Y q v) B)
    (zero : T.proj X.A v B s.i = false) :
    Turn (X.S v) (X.layer T Y q v) B s.i s.j := by
  obtain ⟨R,best,off,turn⟩ := lay.refs _ hs
  have pair := T.sites_pairwise X.A v
  have opposite : ∃ C, MaxWord (X.S v) (X.layer T Y q v) C ∧
      T.proj X.A v C s.i = false ∧ B s.i ≠ C s.i := by
    by_cases e : B s.i = R s.i
    · exact ⟨_,turn.2,by rw [Layout.Round.proj,ParitySites.flip_at pair hs]; exact off,
        by simp [flip,e]⟩
    exact ⟨_,best,off,e⟩
  obtain ⟨C,hC,zC,ne⟩ := opposite
  obtain ⟨g,hg,mark⟩ := lay.marks
  refine ParitySites.reverse_at pair hs (shift_exchange X.B.exchange _ v)
    (fun t ht => lay.equal t ht _ hs) (lay.paid s hs).1 top hC zero zC ne ?_
  intro t ht diff on Z hZ eq
  refine V.regular.no_transfer V.now.peak hg (mark _ hs) (mark _ ht)
    (lay.now_top step top) zero on ⟨diff,?_⟩
  rw [Layout.Round.proj,← eq]
  exact lay.now_top step hZ

theorem flip_at (hs : s ∈ T.sites X.A v) {B : Word m}
    (top : MaxWord (D v) (V.paid v) B) (zero : Y.B.f v B s.i = false) :
    ∃ B', MaxWord (D v) (V.paid v) B' ∧ X.B.f v B' = flip (X.B.f v B) s.i s.j := by
  rw [step.sites] at zero
  have opp := (lay.turn step hs (lay.old_top top) zero).2
  rw [X.B.dom] at opp
  obtain ⟨B',best,eq,_⟩ := lay.fiber.lift opp
  exact ⟨B',best,eq⟩

end GateLayer
end TriangleFree.Search.Position

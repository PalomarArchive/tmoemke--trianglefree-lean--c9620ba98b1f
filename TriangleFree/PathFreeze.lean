-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathClean
public import TriangleFree.PathOff

@[expose] public section

/-!
Freeze just the part of the current prices retained by a contraction.
At the top of an absorbed path the frozen coefficient now includes
the previous charge. Off-path visits commute with every path fee.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
noncomputable section

variable {n m h k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {v : Fin n} {i : Fin m}
    {out : Word m → Fin (h+1) → ZMod 2} {ori : Word m → Bool} {l : Fin (h+1)}
    {T : X.L.Round k} {r : Port n m}

namespace PathView
variable (V : X.PathView (v,i) out ori l)

def withActive {q A c} (act : Active X.L X.S X.G q A c) :
    (X.refresh act).PathView (v,i) out ori l :=
  ⟨V.view,V.base,V.tests,V.ref,V.fees,V.left,V.right,V.exterior,V.ne,V.pair,
    V.nested,V.off,V.linear,V.read,V.child,V.nonneg,V.lower,V.frozen,V.exchange,V.fiber⟩

def projected (L : List (ParitySite m)) := ParitySites.project L ∘ V.view

def Outside (L : List (ParitySite m)) := ∀ s ∈ L, s.i ∈ V.exterior ∧ s.j ∈ V.exterior

theorem outside_site (s : ParitySite m) (hs : s ∈ T.sites X.A v)
    (step : X.Step T Y r) {u : Fin m} (child : u = s.i ∨ u = s.j)
    (ne : u ≠ i) : u ∈ V.exterior := by
  obtain ⟨U,hu,eq,_⟩ := step.child_lift hs child true
  rw [V.linear U hu.1 u ne] at eq
  by_contra no
  simp [no] at eq

theorem outside_tests (clean : V.Clean) {L} (away : V.Outside L) :
    ∀ s ∈ L, ∀ j, s.i ∉ V.tests j ∧ s.j ∉ V.tests j :=
  fun s hs j => ⟨Finset.disjoint_left.mp (clean.1 j) (away s hs).1,
    Finset.disjoint_left.mp (clean.1 j) (away s hs).2⟩

theorem projected_read (clean : V.Clean) {L} (away : V.Outside L)
    (Z) (hZ : Z ∈ D v) (s) (hs : l ≤ s) :
    siteBit V.tests V.ref (V.projected L Z) s = out Z s := by
  rw [projected,Function.comp_apply,project_bit _ _ _ (V.outside_tests clean away),V.read Z hZ s hs]

theorem projected_child {L} (away : V.Outside L)
    (Z) (hZ : Z ∈ D v) : branchBit out ori l Z = V.projected L Z V.left := by
  rw [V.child Z hZ,projected,Function.comp_apply]
  exact (ParitySites.outside (k := V.left) (L := L) (fun s hs =>
    ⟨fun e => V.off.1 (e.symm ▸ (away s hs).1),fun e => V.off.1 (e.symm ▸ (away s hs).2)⟩) _).symm

theorem projected_linear (clean : V.Clean) {L} (away : V.Outside L)
    (pair : L.Pairwise ParitySite.Apart) (Z) (hZ : Z ∈ D v) (u : Fin m) (ne : u ≠ i) :
    ParitySites.project L (X.B.f v Z) u =
      if u ∈ V.exterior then V.projected L Z u else false := by
  by_cases used : ∃ s ∈ L, u = s.i ∨ u = s.j
  · obtain ⟨s,hs,eq⟩ := used
    have ⟨a,b⟩ := away s hs
    have x : s.i ≠ i := fun e => clean.2 (e ▸ a)
    have y : s.j ≠ i := fun e => clean.2 (e ▸ b)
    rw [projected,Function.comp_apply]
    rcases eq with rfl | rfl
    · rw [ite_eq_left a,(ParitySites.simultaneous pair _ s hs).1,
        (ParitySites.simultaneous pair (V.view Z) s hs).1,V.linear Z hZ _ x,
        V.linear Z hZ _ y,ite_eq_left a,ite_eq_left b]
    rw [ite_eq_left b,(ParitySites.simultaneous pair _ s hs).2,
      (ParitySites.simultaneous pair (V.view Z) s hs).2]
  have off : ∀ s ∈ L, u ≠ s.i ∧ u ≠ s.j := fun s hs => not_or.mp fun e => used ⟨s,hs,e⟩
  rw [projected,Function.comp_apply,ParitySites.outside off,ParitySites.outside off,V.linear Z hZ _ ne]

theorem freeze (step : X.Step T Y r) (path : X.CleanPath (v,i) out ori)
    (pos : X.Positive) (clean : V.Clean) {L} (away : V.Outside L) :
    ∃ (F : Word m → ℝ) (a : Prices ℝ (h+1)),
      Exchange ((D v).image (V.projected L)) F ∧
      FiberMax (D v) (priced K Y.H Y.B.π Y.B.fee v) (V.projected L)
        (withFees F V.tests V.ref a) ∧
      (∀ s, 0 ≤ a s) ∧ (∀ s, s < l → a s = 0) ∧
      (l ≠ Fin.last h ∨ ¬T.away (v,i) → 0 < a l) := by
  choose A mem best using fun w =>
    (X.S w).exists_max_image (shift X.G (X.p - Y.p) w) ⟨_,(X.now.peak w).1⟩
  let act : Active X.L X.S X.G (X.p-Y.p) A X.c :=
    ⟨step.prices.old,fun w => ⟨mem w,best w⟩,X.now.single⟩
  let J := V.withActive act
  have raw : (X.refresh act).paid v = priced K Y.H Y.B.π Y.B.fee v := by
    funext U
    rw [paid,(X.refresh act).payment.full,step.raw]
    rfl
  have fib : FiberMax (D v) (priced K Y.H Y.B.π Y.B.fee v) V.view
      (withFees (adjust V.base J.rateAt) V.tests V.ref J.charged) := by
    rw [← raw]
    exact J.live_fiber (path.refresh act).model
  refine ⟨ParitySites.score L _ (adjust V.base J.rateAt),J.charged,?_,
    fib.comp (project_fee L _ _ _ _ _ (V.outside_tests clean away)),?_,?_,?_⟩
  · rw [projected,← Finset.image_image]
    exact ParitySites.exchange L (exchange_adjust V.exchange _)
  · intro s
    apply add_nonneg (V.nonneg s)
    split
    · exact step.prices.old.nonneg _ path.mark
    exact le_rfl
  · intro s hs
    have ne : s ≠ Fin.last h := (hs.trans_le (Fin.le_last _)).ne
    change V.fees s + (if s = Fin.last h then (X.p-Y.p) (v,i) else 0) = 0
    rw [V.lower _ hs,ite_eq_right ne,add_zero]
  intro cond
  change 0 < V.fees l + (if l = Fin.last h then (X.p-Y.p) (v,i) else 0)
  by_cases last : l = Fin.last h
  · have used := cond.resolve_left (not_not_intro last)
    rw [ite_eq_left last,Pi.sub_apply,step.prices.hidden _ used,sub_zero]
    exact add_pos_of_nonneg_of_pos (V.nonneg l) (pos _ path.mark)
  rw [ite_eq_right last,add_zero]
  exact V.frozen last

end PathView
end
end TriangleFree.Search.Position

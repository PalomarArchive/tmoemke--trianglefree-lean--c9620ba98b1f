-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTrace

@[expose] public section

/-!
Expose both children of a site and all side arguments on the way
to an active mark. A static description uses only the stored tables
and frozen fees. At every live price the same exposure still works:
the exterior prices are linear and just one more fee is needed on
the top output.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
noncomputable section

variable {n m h : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) (p : Port n m)
    (out : Word m → Fin (h+1) → ZMod 2) (ori : Word m → Bool)

/-- Levels run from 0 to h. At the view from level l, lower
levels are absent and can be padded with zero fees. -/
structure PathView (l : Fin (h+1)) where
  view : Word m → Word m
  base : Word m → ℝ
  tests : Fin (h+1) → Finset (Fin m)
  ref : Word (h+1)
  fees : Prices ℝ (h+1)
  left : Fin m
  right : Fin m
  exterior : Finset (Fin m)
  ne : left ≠ right
  pair : tests l = {left,right}
  nested : ∀ s, left ∈ tests s ∧ right ∈ tests s
  off : left ∉ exterior ∧ right ∉ exterior
  linear : ∀ Z ∈ D p.1, ∀ i, i ≠ p.2 →
    X.B.f p.1 Z i = if i ∈ exterior then view Z i else false
  read : ∀ Z ∈ D p.1, ∀ s, l ≤ s → siteBit tests ref (view Z) s = out Z s
  child : ∀ Z ∈ D p.1, branchBit out ori l Z = view Z left
  nonneg : ∀ s, 0 ≤ fees s
  lower : ∀ s, s < l → fees s = 0
  frozen : l ≠ Fin.last h → 0 < fees l
  exchange : Exchange ((D p.1).image view) base
  fiber : FiberMax (D p.1) (priced K X.H X.B.π X.B.fee p.1) view
    (withFees base tests ref fees)

structure PathModel : Prop where
  mark : X.L.marked p
  top : ∀ Z ∈ D p.1, out Z (Fin.last h) = if X.B.f p.1 Z p.2 then 1 else 0
  views : ∀ l, Nonempty (X.PathView p out ori l)

def PathFlex := ∀ l, PathTurn (D p.1) (X.paid p.1) (X.B.f p.1) out ori l

/-- Both orientations are available at each level, with the outputs
from that level to the top zero. They can come from different fibers. -/
def PathRefs := ∀ l r, ∃ U, MaxWord (D p.1) (X.paid p.1) U ∧
  (∀ s, l ≤ s → out U s = 0) ∧ branchBit out ori l U = r

namespace PathView
variable {X p out ori} {l : Fin (h+1)} (V : X.PathView p out ori l)

def rateAt (i : Fin m) :=
  if i ≠ p.2 ∧ i ∈ V.exterior then X.p (p.1,i) else 0

def charged (s : Fin (h+1)) := V.fees s + if s = Fin.last h then X.p p else 0

theorem exterior_score (Z : Word m) (hz : Z ∈ D p.1) :
    priceScore X.p p.1 (X.B.f p.1 Z) =
      pay V.rateAt (V.view Z) + X.p p * asScalar (X.B.f p.1 Z p.2) := by
  let f (i : Fin m) : ℝ := if i = p.2 then X.p p * asScalar (X.B.f p.1 Z p.2) else 0
  have eq : ∑ i, f i = X.p p * asScalar (X.B.f p.1 Z p.2) := by simp [f]
  rw [← eq,priceScore,pay,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i = p.2
  · subst i
    simp [rateAt,f,asScalar,indicator]
  rw [V.linear Z hz i e]
  by_cases hi : i ∈ V.exterior <;> simp [rateAt,f,e,hi,asScalar,indicator]

theorem paid_score (path : X.PathModel p out ori) (Z : Word m) (hz : Z ∈ D p.1) :
    withFees (adjust V.base V.rateAt) V.tests V.ref V.charged (V.view Z) =
      withFees V.base V.tests V.ref V.fees (V.view Z) + priceScore X.p p.1 (X.B.f p.1 Z) := by
  rw [V.exterior_score Z hz]
  simp only [withFees,adjust,charged,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,V.read Z hz _ (Fin.le_last _),path.top Z hz]
  cases X.B.f p.1 Z p.2 <;> simp only [asScalar,Bool.false_eq_true,↓reduceIte,
    ZMod.val_zero,ZMod.val_one,Nat.cast_one,Nat.cast_zero] <;> abel

theorem live_fiber (path : X.PathModel p out ori) :
    FiberMax (D p.1) (X.paid p.1) V.view
      (withFees (adjust V.base V.rateAt) V.tests V.ref V.charged) := by
  constructor
  · intro Z hz
    rw [V.paid_score path Z hz,paid,X.payment.full]
    exact add_le_add_left (V.fiber.bound Z hz) _
  intro U hu
  obtain ⟨Z,hz,rfl,eq⟩ := V.fiber.attained U hu
  exact ⟨Z,hz,rfl,by rw [V.paid_score path Z hz,paid,X.payment.full,eq]⟩

theorem top_eq (path : X.PathModel p out ori)
    {Z U : Word m} (hz : Z ∈ D p.1) (hu : U ∈ D p.1)
    (eq : V.view U = flip (V.view Z) V.left V.right) :
    X.B.f p.1 U = X.B.f p.1 Z ∧ ∀ s, l ≤ s → out U s = out Z s := by
  have same (s) (hs : l ≤ s) : out U s = out Z s := by
    rw [← V.read U hu s hs,← V.read Z hz s hs,eq]
    exact siteBit_keep _ _ V.ne (iff_of_true (V.nested s).1 (V.nested s).2)
  refine ⟨?_,same⟩
  funext i
  by_cases e : i = p.2
  · subst i
    have top := same _ (Fin.le_last l)
    rw [path.top U hu,path.top Z hz] at top
    cases ex : X.B.f p.1 U p.2 <;> cases ey : X.B.f p.1 Z p.2 <;> simp_all
  rw [V.linear U hu i e,V.linear Z hz i e]
  by_cases hi : i ∈ V.exterior
  · have a : i ≠ V.left := fun f => V.off.1 (f ▸ hi)
    have b : i ≠ V.right := fun f => V.off.2 (f ▸ hi)
    simp [eq,flip,a,b]
  simp [hi]

include V in
theorem reversible (path : X.PathModel p out ori) (refs : X.PathRefs p out ori)
    (pos : 0 < X.p p ∨ l ≠ Fin.last h) :
    PathTurn (D p.1) (X.paid p.1) (X.B.f p.1) out ori l := by
  have hf := V.live_fiber path
  have mark := X.now.funds.nonneg p path.mark
  have nonneg (s) : 0 ≤ V.charged s := by
    refine add_nonneg (V.nonneg s) ?_
    split <;> first | assumption | exact le_rfl
  have positive : 0 < V.charged l := by
    by_cases last : l = Fin.last h
    · rw [charged,ite_eq_left last]
      exact add_pos_of_nonneg_of_pos (V.nonneg l) (pos.resolve_right (not_not_intro last))
    rw [charged,ite_eq_right last,add_zero]
    exact V.frozen last
  refine ⟨V.view,_,V.left,V.right,hf,V.child,fun _ hz _ hu e => V.top_eq path hz hu e,?_⟩
  intro Z hz zero
  refine path_flexibility (exchange_adjust V.exchange V.rateAt) V.pair V.nested
    nonneg positive ?_ (hf.tight hz).1 ((V.read Z hz.1 _ le_rfl).trans zero)
  intro r
  obtain ⟨U,hu,h0,hr⟩ := refs l r
  refine ⟨V.view U,(hf.tight hu).1,(V.child U hu.1).symm.trans hr,?_⟩
  intro s hs
  have ge : l ≤ s := by
    by_contra! away
    have ne : s ≠ Fin.last h := (away.trans_le (Fin.le_last l)).ne
    simp [charged,ne,V.lower s away] at hs
  exact (V.read U hu.1 s ge).trans (h0 s ge)

end PathView

theorem PathModel.flex {X : Position W D K} {p : Port n m}
    {out : Word m → Fin (h+1) → ZMod 2} {ori : Word m → Bool} (path : X.PathModel p out ori)
    (refs : X.PathRefs p out ori) (pos : 0 < X.p p) : X.PathFlex p out ori :=
  fun l => (path.views l).some.reversible path refs (.inl pos)

end
end TriangleFree.Search.Position

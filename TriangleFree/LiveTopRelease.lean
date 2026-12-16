-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTopFaults

@[expose] public section

/-!
Remove the newest active row when its charge vanishes. The predecessor
gets its frozen charges back. Every untouched group keeps its charge,
including any other group which vanished in the same event.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a : Port n m ⊕ Port n m}
    {T : X.L.Round k} {r : Port n m}

/-- The nonzero groups left over are not required to be disjoint
from the older rows of the history. -/
def Sole (V : Position W D K) (g : Finset (Port n m)) : Prop :=
  ∀ h ∈ V.L.groups, h ≠ g → ∀ p ∈ h, 0 < V.p p

structure Released (T : X.L.Round k) (Y V U : Position W D K) : Prop where
  actual : ∃ A c, ∃ act : Active X.L X.S X.G (X.p - Y.p + V.p) A c, U = X.refresh act
  reopened : Reopened (X := X) T Y V.A V.c U.A U.c
  faults : V.SameFaults U
  witnesses : U.Witnessed
  paid : U.paid = V.paid
  value : U.value = V.value
  fees : ∀ h ∈ X.H, U.payment.fee h = V.payment.fee h
  positive : U.Positive ↔ V.Sole T.fresh

namespace Step
variable (step : X.Step T Y r)
include step

theorem positive_released (pos : X.Positive) (suffix : Y.Suffix V) (zero : V.p r = 0)
    {A c} (act : Active X.L X.S X.G (X.p - Y.p + V.p) A c) :
    (X.refresh act).Positive ↔ V.Sole T.fresh := by
  have funds : Funded Y.L V.p := by rw [← suffix.layout]; exact V.now.funds
  have price (g) (hg : g ∈ X.L.groups) (p) (hp : p ∈ g) :
      (X.refresh act).p p = if g ∈ T.untouched then V.p p else X.p p :=
    step.reopen_price funds zero hg hp
  constructor
  · intro yes g hg ne p hp
    rw [suffix.layout,step.layout] at hg
    have old := ((T.mem_next step.pos).mp hg).resolve_left ne
    have live := (T.mem_untouched.mp old).1
    have hit := yes p ⟨_,live,hp⟩
    rwa [price g live p hp,ite_eq_left old] at hit
  rintro yes p ⟨g,hg,hp⟩
  rw [price g hg p hp]
  by_cases old : g ∈ T.untouched
  · have ne : g ≠ T.fresh := fun e => Finset.disjoint_left.mp (T.fresh_apart old) (e ▸ hp) hp
    rw [ite_eq_left old]
    exact yes _ (by rw [suffix.layout]; exact step.untouched_group old) ne p hp
  rw [ite_eq_right old]
  exact pos _ ⟨_,hg,hp⟩

theorem release (pos : X.Positive) (suffix : Y.Suffix P) (can : P.Positive ∨ P = Y)
    (walk : P.Guided a V l) (ne : l ≠ 0) (zero : V.p r = 0) :
    ∃ U, Released (X := X) T Y V U := by
  have tail := suffix.follow can walk.trace
  have fresh : T.fresh ∈ V.L.groups := by rw [tail.layout]; exact step.fresh_group
  have agree := walk.agree_zero ne fresh step.root zero
  cases walk with
  | start => contradiction
  | @extend Z i hz t prev paid Q seg =>
    have valid : Z.Positive ∨ Z = Y := by
      by_cases empty : i = 0
      · rwa [prev.trace.zero empty]
      exact .inl (paid empty)
    obtain ⟨q,A,c,act,rfl,path⟩ := suffix.follow can prev.trace
    obtain ⟨B,g,old,back,wit,eq,cap,fees⟩ :=
      step.reopen_current path act
        (valid.imp_right (fun e => ⟨congrArg Position.p e,congrArg Position.A e⟩)) seg zero agree
    exact ⟨X.refresh old,⟨B,g,old,rfl⟩,back,step.same_faults tail rfl agree back,wit,eq,
      cap.trans (seg.descent _ seg.positive.le le_rfl).symm,fees,
      step.positive_released pos tail zero old⟩

end Step

theorem Released.rows (h : Released (X := X) T Y V U) : U.H = X.H := by
  obtain ⟨_,_,_,rfl⟩ := h.actual
  rfl

theorem Released.layout (h : Released (X := X) T Y V U) : U.L = X.L := by
  obtain ⟨_,_,_,rfl⟩ := h.actual
  rfl

end TriangleFree.Search.Position

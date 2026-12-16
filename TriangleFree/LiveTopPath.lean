-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExposeOriginal
public import TriangleFree.LiveGuided

@[expose] public section

/-!
Between two insertions, the actual price trace and any maximizing
switches at positive prices supply the path used for layer reversal.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U : Position W D K} {A : Assignment n m} {c : Port n m → Bool}

def Suffix (Y V : Position W D K) :=
  ∃ q A c, ∃ act : Active Y.L Y.S Y.G q A c, V = Y.refresh act ∧ Y.LayerPath q

namespace Suffix

theorem start (Y : Position W D K) : Y.Suffix Y := ⟨_,_,_,Y.now,rfl,.start⟩

theorem switch (s : Y.Suffix V) (act : Active V.L V.S V.G V.p A c) :
    Y.Suffix (V.refresh act) := by
  obtain ⟨q,_,_,_,rfl,path⟩ := s
  exact ⟨q,A,c,act,rfl,path⟩

theorem follow (s : Y.Suffix V) (can : V.Positive ∨ V = Y) (tr : V.Trace U k) :
    Y.Suffix U := by
  induction tr with
  | start => exact s
  | @extend Z i d t prev pos seg ih =>
    have valid : Z.Positive ∨ Z = Y := by
      by_cases zero : i = 0
      · rwa [prev.zero zero]
      exact .inl (pos zero)
    obtain ⟨q,A,c,act,rfl,path⟩ := ih
    refine ⟨_,_,_,seg.keep t seg.positive.le le_rfl,rfl,
      .move path act ?_ seg t seg.positive.le le_rfl⟩
    exact valid.imp_right (fun e => ⟨congrArg Position.p e,congrArg Position.A e⟩)

theorem move (s : Y.Suffix V) (pos : V.Positive) (tr : V.Trace U k) : Y.Suffix U :=
  s.follow (.inl pos) tr

theorem layout (s : Y.Suffix V) : V.L = Y.L := by
  obtain ⟨_,_,_,_,rfl,_⟩ := s
  rfl

theorem rows (s : Y.Suffix V) : V.H = Y.H := by
  obtain ⟨_,_,_,_,rfl,_⟩ := s
  rfl

end Suffix

theorem Trace.suffix (tr : Y.Trace V k) : Y.Suffix V :=
  (Suffix.start Y).follow (.inr rfl) tr

end TriangleFree.Search.Position

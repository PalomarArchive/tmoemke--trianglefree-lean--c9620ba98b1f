-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathClean
public import TriangleFree.LocalTrack

@[expose] public section

/-!
References for every path ending at a current active coordinate.
The predicate z on original words records precisely which outputs
have to be zero for this particular path.
-/
namespace TriangleFree.Search.Position.GateTrack
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {v : Fin n} {t : GateTrack m}

def Paths (t : GateTrack m) (X : Position W D K) (v : Fin n) : Prop :=
  ∀ i p z, t i p z → ∃ (h : ℕ) (out : Word m → Fin (h+1) → ZMod 2),
    X.CleanPath (v,i) out p.1 ∧ X.PathStart (v,i) out p.1 ∧
    ∀ U, z U ↔ ∀ a, out U a = 0

theorem empty_paths (X : Position W D K) (v : Fin n) : (empty m).Paths X v :=
  fun _ _ _ h => False.elim h

namespace Paths
variable (h : t.Paths X v)
include h

theorem refs : t.Refs (D v) (X.paid v) := by
  intro i p z tracked b
  obtain ⟨_,out,_,start,eq⟩ := h i p z tracked
  obtain ⟨U,hu,hz,orient,_⟩ := start 0 b
  exact ⟨U,hu,(eq U).mpr (fun a => hz a (Fin.zero_le a)),by simpa [branchBit] using orient⟩

theorem switch (pos : X.Positive) {A c} (act : Active X.L X.S X.G X.p A c) :
    t.Paths (X.refresh act) v := by
  have eq : (X.refresh act).paid = X.paid := by
    funext w U
    rw [paid,paid,(X.refresh act).payment.full,X.payment.full]
    rfl
  intro i p z tracked
  obtain ⟨j,out,path,start,hz⟩ := h i p z tracked
  refine ⟨j,out,path.refresh act,PathRefs.start ?_ (pos _ path.mark),hz⟩
  rw [PathRefs,eq]
  exact start.refs

theorem move (tr : X.Trace Y k) (pos : Y.Positive) : t.Paths Y v := by
  intro i p z tracked
  obtain ⟨j,out,path,start,hz⟩ := h i p z tracked
  have clean : Y.CleanPath (v,i) out p.1 := by
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact path.refresh act
  exact ⟨j,out,clean,(tr.path_refs path.model start).start (pos _ clean.mark),hz⟩

end Paths
end TriangleFree.Search.Position.GateTrack

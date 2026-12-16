-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertPairSwap
public import TriangleFree.CertWind
public import TriangleFree.CertHeightTies
public import TriangleFree.CertPost
public import TriangleFree.CertSplit

@[expose] public section

/-!
A positive tied block with strictly lower remaining heights provides
neutral switches after any permutation of any part of the block. The
height comparison, the original lifts and the regularity of the final
cut of the block are all derived from the given history.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual TriangleFree.Dual.Reorder
open TriangleFree.Search.Position (forestAt)

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y : Cut W D K} {Z : Position W D K}
    {L B J : Fin n → List (ParitySite m)} {R M V : List (Row n m)}
    {p q : Port n m → ℝ} {H : ℝ}

theorem Pull.tied (h : P.Chronicle X L R) (tie : X.Pull Y B M p q)
    (tail : Y.Pull Z.cut J V q Z.p) (pos : 0 < H)
    (eq : ∀ a ∈ M, Z.rowHeight a = H) (lt : ∀ a ∈ V, Z.rowHeight a < H)
    (refs : ∀ v, (forestAt (fun v => L v ++ B v ++ J v) v).Refs (D v) (Z.paid v))
    (R' H' : Fin n → List (ParitySite m)) (ord : ∀ v, (B v).Perm (R' v ++ H' v)) :
    ZeroAfter H' X.S (shift X.G p) R' := by
  obtain ⟨O,later,mapO,low⟩ := tail.bound pos lt
  have above := tail.fragment.gates
  obtain ⟨N,view,mapN,cols⟩ := tie.wind later above
  have sites (v) : (N v).map Prod.fst = B v ++ J v := by rw [mapN,mapO]
  obtain ⟨pair,marks⟩ := tie.fragment.tied_sites above eq
  have mark (v) (s) (hs : s ∈ B v) : Y.L.marked (v,s.i) := by
    obtain ⟨g,hg,_,mem,_⟩ := marks v s hs
    exact ⟨g,hg,mem⟩
  have off (v) (s) (hs : s ∈ B v) := (trim_zero (L := B) (v := v) hs q).1
  have active := tie.fragment.tied_rows above eq
  obtain ⟨dom,fiber⟩ := tie.fragment.post (tie.raw active)
  have reg := (h.append tie.fragment).projection.freeRegular
  intro v s hs
  have mem := (ord v).mem_iff.mpr (List.mem_append_right _ hs)
  have target : pathHeight (N v) s.i = H := by
    rcases cols v s.i with ⟨no,_⟩ | ⟨_,a,ha,e⟩
    · exact (no ⟨s,mem,.inl rfl⟩).elim
    exact e.trans (eq a ha)
  refine h.projection.permuted_zero refs pair sites view.nonneg view.paid dom fiber
    reg mark off v (ord v) s hs ?_ ?_
  · intro i
    rw [target]
    rcases cols v i with ⟨_,e⟩ | ⟨_,a,ha,e⟩
    · exact (e.trans_lt (low v i)).le
    exact (e.trans (eq a ha)).le
  intro i same
  rcases cols v i with ⟨_,e⟩ | ⟨hit,_⟩
  · exact ((e.trans_lt (low v i)).ne (same.trans target)).elim
  exact hit

end TriangleFree.Search.Cut

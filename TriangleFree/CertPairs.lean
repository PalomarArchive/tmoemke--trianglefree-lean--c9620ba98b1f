-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertPairFiber
public import TriangleFree.CertBonusClear
public import TriangleFree.ReorderPermutation

@[expose] public section

/-!
Extract a neutral pair for any desired visit at any intermediate
permutation of a tied block. The two orientations come from the
terminal forest. The regularity test uses the cut after the whole
block and does not depend on the chosen permutation.
-/
namespace TriangleFree.Search.Cut.ProjectionHistory
open TriangleFree.Dual TriangleFree.Dual.Reorder TriangleFree.ParitySites
open TriangleFree.Search.Position (forestAt GateTrack)

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y : Cut W D K} {Z : Position W D K} {q q' : Port n m → ℝ}
    {L B J : Fin n → List (ParitySite m)} {N : Fin n → List (ParitySite m × ℝ)}
    (hist : P.ProjectionHistory X L)
    (refs : ∀ v, (forestAt (fun v => L v ++ B v ++ J v) v).Refs (D v) (Z.paid v))
    (pair : ∀ v, (B v).Pairwise ParitySite.Apart)
    (sites : ∀ v, (N v).map Prod.fst = B v ++ J v)
    (nn : ∀ v, ∀ p ∈ N v, 0 ≤ p.2)
    (paid : ∀ v U, Z.paid v U = priced K X.H X.B.π X.B.fee v U +
      priceScore q v (X.B.f v U) + total (N v) (X.B.f v U))
    (dom : ∀ v, Y.S v = (X.S v).image (project (B v)))
    (fiber : ∀ v, FiberMax (X.S v) (shift X.G q v) (project (B v)) (shift Y.G q' v))
    (free : Y.L.FreeRegular Y.S Y.G Y.L.groups)
    (mark : ∀ v, ∀ s ∈ B v, Y.L.marked (v,s.i))
    (off : ∀ v, ∀ s ∈ B v, q' (v,s.i) = 0)

include hist refs pair sites paid

theorem block_reference (v : Fin n) (s : ParitySite m) (hs : s ∈ B v) (b : Bool) :
    ∃ U, MaxWord (X.S v) (withFees (shift X.G q v) (columns (N v))
      (offsets (N v)) (charges (N v))) U ∧
      Clear (columns (N v)) (offsets (N v)) (charges (N v)) U s.i ∧
      U s.i = b ∧ s.project U s.i = false := by
  obtain ⟨U,top,first,zero,path⟩ := Position.GateTrack.forest_site
    (L := L v) (J := J v) (refs v) (pair v) hs b
  refine ⟨X.B.f v U,?_,?_⟩
  · rw [X.B.dom]
    exact ((suffix_fiber (paid v)).tight top).1
  rw [hist.map]
  exact ⟨clear_of_unlit (by rw [sites]; exact path),first,zero⟩

include nn dom fiber free mark off

theorem permuted_zero (v : Fin n) {R M : List (ParitySite m)}
    (ord : (B v).Perm (R ++ M)) (s : ParitySite m) (hs : s ∈ M)
    (cap : ∀ i, pathHeight (N v) i ≤ pathHeight (N v) s.i)
    (top : ∀ i, pathHeight (N v) i = pathHeight (N v) s.i → ∃ t ∈ B v, i = t.i ∨ i = t.j) :
    ∃ U ∈ (X.S v).image (project R), s.project U s.i = false ∧
      flip U s.i s.j ∈ (X.S v).image (project R) ∧
      score R (X.S v) (shift X.G q v) (flip U s.i s.j) = score R (X.S v) (shift X.G q v) U := by
  have mem := ord.mem_iff.mpr (List.mem_append_right _ hs)
  obtain ⟨U,hu,cu,u,zero⟩ := hist.block_reference refs pair sites paid v s mem false
  obtain ⟨V,hv,cv,w,_⟩ := hist.block_reference refs pair sites paid v s mem true
  have diff : U s.i ≠ V s.i := by rw [u,w]; decide
  have avoid (t) (ht : t ∈ B v) (_ : s.i ≠ t.i) :
      ∀ A ∈ (X.S v).image (project (B v)),
      flip A s.i t.i ∈ (X.S v).image (project (B v)) →
        shift Y.G q' v (flip A s.i t.i) ≠ shift Y.G q' v A := by
    rw [← dom]
    exact no_flip_at_prices free Z (mark v _ mem) (mark v _ ht) (off v _ mem) (off v _ ht)
  have pre : B v <+: (N v).map Prod.fst := ⟨J v,(sites v).symm⟩
  obtain ⟨memR,left,right,turn,tie⟩ := permuted_pair (pair v)
    (shift_exchange X.B.exchange q v) (fiber v) (columns_both (pair v) pre)
    (charges_nonneg (nn v)) (by simpa only [height_eq] using cap)
    (by simpa only [height_eq] using top) hu hv cu cv diff avoid ord hs
  refine ⟨_,memR,?_,turn,tie⟩
  rw [s.mark,left,right,← s.mark]
  exact zero

theorem initial_zero (v : Fin n) (s : ParitySite m) (hs : s ∈ B v)
    (cap : ∀ i, pathHeight (N v) i ≤ pathHeight (N v) s.i)
    (top : ∀ i, pathHeight (N v) i = pathHeight (N v) s.i → ∃ t ∈ B v, i = t.i ∨ i = t.j) :
    ∃ U ∈ X.S v, s.project U s.i = false ∧ flip U s.i s.j ∈ X.S v ∧
      shift X.G q v (flip U s.i s.j) = shift X.G q v U := by
  simpa only [project,score,Finset.image_id] using
    hist.permuted_zero refs pair sites nn paid dom fiber free mark off v
      (R := []) (M := B v) (.refl _) s hs cap top

end TriangleFree.Search.Cut.ProjectionHistory

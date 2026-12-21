-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.NormalTime
public import BitMatch.QuerySpec
public import BitMatch.ScreenBaseSpec

@[expose] public section

/-! The plan used for all threshold and coordinate tests has precisely
the rows of the normalized system, including the zero rows. -/
namespace BitMatch.Caller
open TriangleFree RationalLP

variable {n m d r : ℕ} (G : Graph n m) (M : Word m)

def datum : Dense.Input :=
  (n, List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)), List.ofFn M)

private theorem axis_eq (i : Fin m) :
    axis (datum G M) i.val = List.ofFn (G.elementary M (.inl i)) := by
  simp only [axis, datum, Scan.ofFn_at, List.length_ofFn, negUnit_eq, Graph.elementary]
  cases M i
  · rfl
  · exact (List.ofFn_const m (0 : ℚ)).symm

private theorem meets_eq (v : Fin n) (i : Fin m) :
    meets (datum G M) v.val i.val = true ↔ (G.edge i).1 = v ∨ (G.edge i).2 = v :=
  Scan.endsAt_spec G M ∅ i v

private theorem used_eq (v : Fin n) :
    used (datum G M) v.val = 2 ↔ G.degree M v = 2 := by
  have count : used (datum G M) v.val = (G.starEdges M v).card :=
    Scan.deg_spec G M ∅ M v
  rw [count, ← G.card_starEdges]
  norm_cast

private theorem cap_eq (v : Fin n) :
    cap (datum G M) v.val = List.ofFn (G.elementary M (.inr v)) := by
  have msize : (datum G M).2.1.length = m := List.length_ofFn
  simp only [cap, msize, decide_eq_true_eq, used_eq, Graph.elementary]
  split
  · apply Codec.tabulate
    intro i
    simp only [Graph.incidence, Dense.bit, meets_eq]
  · exact (List.ofFn_const m (0 : ℚ)).symm

private theorem basic_eq :
    basic (datum G M) = List.ofFn (fun j : Fin (m+n) =>
      List.ofFn (G.elementary M (Fin.append Sum.inl Sum.inr j))) := by
  have msize : (datum G M).2.1.length = m := List.length_ofFn
  rw [basic, msize, List.ofFn_add]
  simp only [Fin.append_left', Fin.append_right]
  exact congrArg₂ List.append (Codec.tabulate (axis_eq G M)) (Codec.tabulate (cap_eq G M))

private theorem normalized_eq (build : Dense.Input → List (List ℚ)) (L : Lift m d r)
    (hb : build (datum G M) =
      List.ofFn fun i => List.ofFn (Fin.append (L.edgeRow i) (L.auxRow i))) :
    normalized build (datum G M) d = packRows (G.normalRows M L) := by
  have hsign : (datum G M).2.2.map Dense.dir = List.ofFn (sign M) := by
    rw [datum]
    dsimp only
    rw [List.map_ofFn]
    rfl
  rw [normalized, hb, basic_eq, hsign, pad_eq, Graph.normalRows, pack_append, pack_eqRows,
    Graph.coneRows, pack_append]
  simp only [nullRows, List.map_ofFn, Function.comp_def, pad_eq]
  rfl

theorem plan_spec (k : ℕ) (build : Dense.Input → List (List ℚ)) (G : Graph n m)
    (M : Word m) (w : Vec m) (L : Lift m d r) (hd : (cells k (n,m)).length = d)
    (hb : build (n, List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)), List.ofFn M) =
      List.ofFn fun i => List.ofFn (Fin.append (L.edgeRow i) (L.auxRow i))) :
    plan k build ((n, List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)), List.ofFn w),
      List.ofFn M) = (List.ofFn w,d,packRows (G.normalRows M L)) := by
  simp only [plan, List.length_ofFn, hd]
  exact congrArg (fun rows => (List.ofFn w,d,rows)) (normalized_eq G M build L hb)

end BitMatch.Caller

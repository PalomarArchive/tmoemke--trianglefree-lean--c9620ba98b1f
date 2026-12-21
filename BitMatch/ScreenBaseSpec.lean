-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenBase
public import BitMatch.ScreenRange
public import BitMatch.CellsSpec
public import TriangleFree.FilterBase

@[expose] public section

/-! Agreement of the indexed graph tables with the finite graph. -/
namespace BitMatch.Scan
open TriangleFree Graph Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

def raw : Input :=
  (n, List.ofFn fun i => ((G.edge i).1.val, (G.edge i).2.val), List.ofFn M, cellCode s)

def rep (p : Fin n × Star m) : Report := (p.1.val, starCode p.2)

@[simp] theorem raw_n : (raw G M s).1 = n := rfl
@[simp] theorem raw_m : (raw G M s).2.1.length = m := List.length_ofFn
@[simp] theorem raw_edges (i : Fin m) :
    (raw G M s).2.1.getD i.val (0,0) = ((G.edge i).1.val,(G.edge i).2.val) :=
  ofFn_at (fun j => ((G.edge j).1.val,(G.edge j).2.val)) i (0,0)
@[simp] theorem raw_word (i : Fin m) : (raw G M s).2.2.1.getD i.val false = M i :=
  ofFn_at M i false
@[simp] theorem raw_s : (raw G M s).2.2.2 = cellCode s := rfl

@[simp] theorem all_cells (f : Report → Bool) :
    (cellCode s).all f = true ↔ ∀ p ∈ s, f (rep p) = true := by
  rw [List.all_eq_true]
  constructor
  · rintro h ⟨v,a⟩ hp
    exact h _ ((mem_cellCode s v a).mpr hp)
  · intro h p hp
    obtain ⟨v,a,ha,rfl⟩ := (mem_cellCode_iff s).mp hp
    exact h (v,a) ha

@[simp] theorem any_cells (f : Report → Bool) :
    (cellCode s).any f = true ↔ ∃ p ∈ s, f (rep p) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨v,a,ha,rfl⟩ := (mem_cellCode_iff s).mp hp
    exact ⟨(v,a),ha,h⟩
  · rintro ⟨⟨v,a⟩,hp,h⟩
    exact ⟨_,(mem_cellCode s v a).mpr hp,h⟩

@[simp] theorem readN_spec (i : Fin m) : readN (raw G M s,i.val) = scanN s i := by
  apply Bool.eq_iff_iff.mpr
  simp only [readN, raw_s, any_cells, rep, starCode, decide_eq_true_eq, mem_smallCode,
    scanN, said, mem_biUnion]

@[simp] theorem queried_spec (v : Fin n) : queried (raw G M s,v.val) = true ↔ v ∈ queries s := by
  simp only [queried, raw_s, any_cells, rep, decide_eq_true_eq, Fin.val_inj, queries,
    mem_image]

@[simp] theorem endsAt_spec (i : Fin m) (v : Fin n) : endsAt (raw G M s,i.val,v.val) = true ↔
    (G.edge i).1 = v ∨ (G.edge i).2 = v := by
  simp only [endsAt, raw_edges, Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj]

@[simp] theorem triple_spec (i j k : Fin m) :
    triple (raw G M s,i.val,j.val,k.val) = true ↔
    (G.edge i).1 = (G.edge j).1 ∧ (G.edge i).2 = (G.edge k).1 ∧
    (G.edge j).2 = (G.edge k).2 := by
  simp only [triple, raw_edges, Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj, and_assoc]

@[simp] theorem deg_spec (U : Word m) (v : Fin n) :
    deg (raw G M s,List.ofFn U,v.val) = (G.starEdges U v).card := by
  simp only [deg, raw_m, card_range, Bool.and_eq_true, endsAt_spec, ofFn_at, starEdges]

end BitMatch.Scan

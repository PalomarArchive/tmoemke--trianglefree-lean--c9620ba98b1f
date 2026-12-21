-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Dense
public import CslibFrontier.Foundations.Data.List.Lookup
public import BitMatch.CellsSpec
public import TriangleFree.IndexVector
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
The bit-level construction generates precisely the indexed matrix.
A marginal row adds one pair to each old record. The added pair may
already occur, so the proof compares membership, including in this case.
-/
namespace BitMatch.Dense
open TriangleFree
open TriangleFree.Query (Table)

set_option synthInstance.maxSize 1024

variable {n m k : ℕ}

abbrev Record (n m : ℕ) := Finset (Fin n × Graph.Star m)
abbrev Col (n m k : ℕ) := Query.Cell (Fin n) (Graph.Star m) k
abbrev Row (n m k : ℕ) := Query.Row (Fin n) (Graph.Star m) k m
abbrev table (n m k : ℕ) := (Table.fin n).columns (Graph.starTable m) k

def input (G : Graph n m) (M : Word m) : Input :=
  (n, List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)), List.ofFn M)

private theorem same_code (s t : Record n m) :
    same (cellCode s) (cellCode t) = true ↔ s = t := by
  rw [same_iff]
  constructor
  · intro h
    apply Finset.ext
    rintro ⟨v,a⟩
    exact (mem_cellCode s v a).symm.trans ((h _).trans (mem_cellCode t v a))
  · rintro rfl _
    rfl

private theorem mem_added (v : Fin n) (a : Graph.Star m) (s : Record n m) (p : ℕ × StarData) :
    p ∈ (v.val,starCode a) :: cellCode s ↔ p ∈ cellCode (insert (v,a) s) := by
  simp only [List.mem_cons, mem_cellCode_iff, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro (rfl | ⟨v',a',h,rfl⟩)
    · exact ⟨v,a,.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨v',a',.inr h,rfl⟩
  · rintro ⟨v',a',(⟨rfl,rfl⟩ | h),rfl⟩
    · exact .inl rfl
    · exact .inr ⟨v',a',h,rfl⟩

private theorem same_added (v : Fin n) (a : Graph.Star m) (s t : Record n m) :
    same ((v.val,starCode a) :: cellCode s) (cellCode t) = true ↔ insert (v,a) s = t := by
  rw [← same_code, same_iff, same_iff]
  simp only [mem_added]

private theorem at_column (s t : Col n m k) (q : ℚ) :
    contribution (cellCode t.val) (q,cellCode s.val) = Table.contribution t (q,s) := by
  simp only [contribution,Table.contribution,same_code,Subtype.val_inj]

private theorem at_added (s t : Col n m k) (v : Fin n) (a : Graph.Star m) (q : ℚ)
    (hs : s.val.card < k) :
    contribution (cellCode t.val) (q,(v.val,starCode a) :: cellCode s.val) =
      Table.contribution t (q,Table.cell k (insert (v,a) s.val)) := by
  have hc : (insert (v,a) s.val).card ≤ k := (Finset.card_insert_le _ _).trans hs
  simp only [contribution,Table.contribution,same_added,Table.cell,dite_eq_left hc,Subtype.ext_iff]

private theorem at_single (t : Col n m k) (v : Fin n) (a : Graph.Star m) (q : ℚ)
    (hk : 0 < k) :
    contribution (cellCode t.val) (q,[(v.val,starCode a)]) =
      Table.contribution t (q,Table.cell k {(v,a)}) := by
  have he : cellCode (∅ : Record n m) = [] :=
    List.length_eq_zero_iff.mp ((length_cellCode _).trans rfl)
  simpa only [he,Finset.insert_empty] using
    at_added (⟨∅,by simp⟩ : Col n m k) t v a q hk

variable (G : Graph n m) (M : Word m)

theorem cols_spec (k : ℕ) :
    cols k (input G M) = (table n m k).entries.map fun c => cellCode c.val := by
  simpa only [cols, input, List.length_ofFn] using cells_spec n m k

theorem cols_length (k : ℕ) :
    (cols k (input G M)).length = Graph.indexedDim n m k := by
  rw [cols_spec, List.length_map]
  rfl

private theorem forks_spec (k : ℕ) :
    forks k (input G M) =
      ((table n m k).prod ((Table.fin n).prod Table.flags)).entries.map
        (fun r => (cellCode r.1.val, r.2.1.val, r.2.2)) := by
  rw [forks,cols_spec]
  change ((table n m k).entries.map _).product ((List.range n).product [false,true]) = _
  rw [enum_fin, show [false,true] = Table.flags.entries.map id from rfl, enum_product, enum_product]
  rfl

private theorem links_spec :
    links (input G M) =
      ((Table.fin m).prod Table.flags).entries.map (fun r => (r.1.val, r.2)) := by
  simp only [links, input, List.length_ofFn, enum_fin]
  exact enum_product (List.finRange m) [false,true] Fin.val id

private theorem edgeBlock_spec (i : Fin m) (b : Bool) :
    edgeBlock (input G M) (i.val,b) = List.ofFn (Query.dir b • Query.δ i) := by
  simp only [edgeBlock, input, List.length_ofFn]
  simp only [enum_fin, List.map_map,
    Function.comp_def, List.ofFn_eq_map, decide_eq_true_eq, Fin.val_inj]
  rfl

variable (test : Record n m → Prop) (acc : Record n m → Bool)

def row (r : Row n m k) : List ℚ :=
  List.ofFn (Query.edge r) ++ List.ofFn
    ((table n m k).entriesAux (Graph.starTable m) (G.starSpec test) M acc r)

private theorem row_eq (r : Row n m k) (es : List ℚ) (ts : Terms)
    (he : es = List.ofFn (Query.edge r))
    (ht : ∀ c : Col n m k, ts.map (contribution (cellCode c.val)) =
      ((Graph.starTable m).plan (G.starSpec test) M acc r).2.map (Table.contribution c)) :
    es ++ tabulate (cols k (input G M)) ts = row G M test acc r := by
  rw [row, ← Table.tabulate_eq, he, cols_spec]
  simp only [tabulate, Table.tabulate, List.map_map, Function.comp_def, ht]

private theorem nonnegative_eq (s : Col n m k) :
    pad k (input G M) (nonnegative (cellCode s.val)) =
      row G M test acc (k := k) (.inl s) := by
  apply row_eq
  · simp only [input, List.length_ofFn, Query.edge]
    exact (List.ofFn_const m (0 : ℚ)).symm
  · intro c
    simp only [nonnegative, Table.plan, List.map_singleton, at_column]

private theorem legal_eq (sc : Screen) (s : Col n m k)
    (h : sc (n,(input G M).2.1,List.ofFn M,cellCode s.val) = acc s.val) :
    pad k (input G M) (legal sc (input G M) (cellCode s.val)) =
      row G M test acc (k := k) (.inr (.inl s)) := by
  apply row_eq
  · simp only [input, List.length_ofFn, Query.edge]
    exact (List.ofFn_const m (0 : ℚ)).symm
  · intro c
    simp only [legal, Table.plan, input] at h ⊢
    simp only [h]
    split <;> simp only [List.map_nil, List.map_singleton, at_column]

private theorem marginal_eq (s : Col n m k) (v : Fin n) (b : Bool) :
    pad k (input G M) (marginal k (input G M) (cellCode s.val,v.val,b)) =
      row G M test acc (k := k) (.inr (.inr (.inl (s,v,b)))) := by
  apply row_eq
  · simp only [input, List.length_ofFn, Query.edge]
    exact (List.ofFn_const m (0 : ℚ)).symm
  · intro c
    simp only [marginal, Table.plan, length_cellCode, decide_eq_true_eq]
    split
    · rename_i hs
      simp only [input, List.length_ofFn, stars_spec, List.map_cons, List.map_map,
        Function.comp_def, at_column, at_added _ _ _ _ _ hs, dir, Query.dir]
    · rfl

private theorem output_eq (i : Fin m) (b : Bool) (hk : 0 < k) :
    lastRow k (input G M) (i.val,b) =
      row G M test acc (k := k) (.inr (.inr (.inr (i,b)))) := by
  apply row_eq
  · exact edgeBlock_spec G M i b
  · intro c
    simp only [output, Table.plan, input, List.length_ofFn, stars_spec, List.map_map,
      Function.comp_def, List.getD_ofFn, at_single _ _ _ _ hk]
    apply List.map_congr_left
    intro a _
    have he : decide (i.val ∈ (starCode a).1) = decide (i ∈ a.1.val) := by
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,starCode,mem_smallCode])
    rw [he]
    rfl

private theorem matrix_rows (k : ℕ) :
    let X := Table.fin n
    let Y := Graph.starTable m
    let L := X.matrix Y (G.starSpec test) M k acc
    (X.rows Y k m).entries.map (row G M test acc) =
      List.ofFn (fun i => List.ofFn (Fin.append (L.edgeRow i) (L.auxRow i))) := by
  dsimp only
  conv_lhs =>
    rw [← List.ofFn_get ((Table.fin n).rows (Graph.starTable m) k m).entries, List.map_ofFn]
  simp only [Table.matrix, Function.comp_def, row, List.ofFn_fin_append, table]

/-- Every entry and the complete row and column order agree. The test only
has to agree with the supplied predicate on records of size at most k. -/
theorem matrix_spec (k : ℕ) (sc : Screen) (hk : 0 < k)
    (h : ∀ s : Record n m, s.card ≤ k →
      sc (n,(input G M).2.1,List.ofFn M,cellCode s) = acc s) :
    let L := (Table.fin n).matrix (Graph.starTable m) (G.starSpec test) M k acc
    build k sc (input G M) =
      List.ofFn (fun i => List.ofFn (Fin.append (L.edgeRow i) (L.auxRow i))) := by
  dsimp only
  rw [← matrix_rows G M test acc k]
  simp only [build, forks_spec, links_spec, cols_spec, Table.rows, Table.plus, List.map_append,
    List.map_map, Function.comp_def, table]
  refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_))
  · exact List.map_congr_left fun s _ => nonnegative_eq G M test acc s
  · exact List.map_congr_left fun s _ => legal_eq G M test acc sc s (h s.val s.property)
  · exact List.map_congr_left fun r _ => marginal_eq G M test acc r.1 r.2.1 r.2.2
  · exact List.map_congr_left fun r _ => output_eq G M test acc r.1 r.2 hk

theorem tabulated_spec (k : ℕ) (sc : Screen) (hk : 0 < k)
    (h : ∀ s : Record n m, s.card ≤ k →
      sc (n,(input G M).2.1,List.ofFn M,cellCode s) = acc s) :
    build k sc (input G M) =
      List.ofFn (fun i => List.ofFn (Fin.append
        ((G.tabulatedLift M k acc).edgeRow i) ((G.tabulatedLift M k acc).auxRow i))) := by
  rw [Graph.tabulatedLift_eq]
  exact matrix_spec G M (G.Screen M) acc k sc hk h

end BitMatch.Dense

-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.CellsList
public import TriangleFree.IndexStars

@[expose] public section

/-! The list generator gives exactly the answers and bounded columns of the
indexed lift, with the same order. No search for a column permutation is
necessary. -/
namespace BitMatch
open TriangleFree TriangleFree.Query
set_option synthInstance.maxSize 1024

theorem enum_sets {α β : Type} [DecidableEq α] (X : Table α) (k : ℕ) (f : α → β) :
    bounded k (X.entries.map f) = (X.sets k).entries.map
      (fun s => (X.entries.filter fun x => decide (x ∈ s.val)).map f) := by
  rw [enum_bounded k X.nodup f]
  simp only [Table.sets, List.map_pmap]
  exact (List.pmap_eq_map
    (f := fun s : Finset α => (X.entries.filter fun x => decide (x ∈ s)).map f)
    (fun s => (X.mem_bounded k s).mp)).symm

variable {m n : ℕ}

def smallCode (s : Graph.Small m) : List ℕ :=
  ((List.finRange m).filter fun i => decide (i ∈ s.val)).map Fin.val

def starCode (s : Graph.Star m) : StarData :=
  (smallCode s.1, smallCode s.2.1, s.2.2.1, s.2.2.2.1,
    List.ofFn fun i => (s.2.2.2.2 i).val)

def cellCode (s : Finset (Fin n × Graph.Star m)) : CellData :=
  (((Table.fin n).prod (Graph.starTable m)).entries.filter fun p => decide (p ∈ s)).map
    (fun p => (p.1.val,starCode p.2))

theorem mem_smallCode (s : Graph.Small m) (i : Fin m) : i.val ∈ smallCode s ↔ i ∈ s.val :=
  enum_mem (Table.fin m).covers Fin.val_injective s.val i

theorem length_smallCode (s : Graph.Small m) : (smallCode s).length = s.val.card :=
  enum_size (Table.fin m).covers (Table.fin m).nodup Fin.val s.val

theorem nodup_smallCode (s : Graph.Small m) : (smallCode s).Nodup :=
  ((Table.fin m).nodup.filter _).map Fin.val_injective

theorem smallCode_inj (m : ℕ) : Function.Injective (smallCode (m := m)) := by
  intro s t h
  apply Subtype.ext
  ext i
  rw [← mem_smallCode, h, mem_smallCode]

theorem starCode_inj (m : ℕ) : Function.Injective (starCode (m := m)) := by
  rintro ⟨x,y,b,c,t⟩ ⟨x',y',b',c',t'⟩ h
  simp only [starCode, Prod.mk.injEq, (smallCode_inj m).eq_iff, List.ofFn_injective.eq_iff] at h
  obtain ⟨rfl,rfl,rfl,rfl,e⟩ := h
  have ht : t = t' := funext fun i => Fin.ext (congrFun e i)
  rw [ht]

private theorem pair_inj (n m : ℕ) :
    Function.Injective (fun p : Fin n × Graph.Star m => (p.1.val, starCode p.2)) :=
  fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (starCode_inj m (congrArg Prod.snd h))

theorem mem_cellCode (s : Finset (Fin n × Graph.Star m)) (v : Fin n) (a : Graph.Star m) :
    (v.val,starCode a) ∈ cellCode s ↔ (v,a) ∈ s :=
  enum_mem ((Table.fin n).prod (Graph.starTable m)).covers (pair_inj n m) s (v,a)

theorem mem_cellCode_iff {p : ℕ × StarData} (s : Finset (Fin n × Graph.Star m)) :
    p ∈ cellCode s ↔ ∃ v a, (v,a) ∈ s ∧ (v.val,starCode a) = p := by
  simp only [cellCode, List.mem_map, List.mem_filter, Table.covers, true_and,
    decide_eq_true_eq, Prod.exists]

theorem length_cellCode (s : Finset (Fin n × Graph.Star m)) :
    (cellCode s).length = s.card :=
  enum_size ((Table.fin n).prod (Graph.starTable m)).covers
    ((Table.fin n).prod (Graph.starTable m)).nodup _ s

theorem nodup_cellCode (s : Finset (Fin n × Graph.Star m)) : (cellCode s).Nodup :=
  (((Table.fin n).prod (Graph.starTable m)).nodup.filter _).map (pair_inj n m)

theorem cellCode_inj (n m : ℕ) : Function.Injective (cellCode (n := n) (m := m)) := by
  intro s t h
  ext ⟨v,a⟩
  rw [← mem_cellCode, h, mem_cellCode]

theorem tags_spec (k : ℕ) : tags k = (Graph.tagTable k).entries.map
    (fun f => List.ofFn fun i => (f i).val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tags, enum_fin 3, ih, enum_product, List.map_map]
    rw [Graph.tagTable, Table.transport, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ]

theorem stars_spec (m : ℕ) : stars m = (Graph.starTable m).entries.map starCode := by
  have parts : bounded 2 (List.range m) = ((Table.fin m).sets 2).entries.map smallCode := by
    rw [enum_fin m]
    exact enum_sets (Table.fin m) 2 Fin.val
  have flags : [false,true] = Table.flags.entries.map id := rfl
  unfold stars
  dsimp only
  rw [parts, flags, tags_spec, enum_product, enum_product, enum_product, enum_product]
  rfl

theorem cells_spec (n m k : ℕ) : cells k (n,m) =
    ((Table.fin n).columns (Graph.starTable m) k).entries.map (fun p => cellCode p.val) := by
  unfold cells
  dsimp only
  rw [stars_spec, enum_fin n, enum_product]
  exact enum_sets ((Table.fin n).prod (Graph.starTable m)) k (fun p => (p.1.val, starCode p.2))

end BitMatch

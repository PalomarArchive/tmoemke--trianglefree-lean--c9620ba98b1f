-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.QueryRows

@[expose] public section

/-! Explicit, duplicate-free lists of queries. To enumerate sets of size at most
k we run the fixed-length sublist generator only at lengths 0 through k.
The multiset identities below certify the resulting lists. -/
namespace TriangleFree.Query

structure Table (α : Type) where
  entries : List α
  covers : ∀ a, a ∈ entries
  nodup : entries.Nodup

namespace Table
variable {α β : Type}

def fin (n : ℕ) : Table (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, List.nodup_finRange n⟩

def flags : Table Bool := ⟨[false,true], by decide, by decide⟩

def prod (X : Table α) (Y : Table β) : Table (α × β) where
  entries := X.entries ×ˢ Y.entries
  covers := fun (a,b) => List.mem_product.mpr ⟨X.covers a,Y.covers b⟩
  nodup := X.nodup.product Y.nodup

def plus (X : Table α) (Y : Table β) : Table (α ⊕ β) where
  entries := X.entries.map Sum.inl ++ Y.entries.map Sum.inr
  covers := by
    rintro (a|b)
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,X.covers a,rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,Y.covers b,rfl⟩))
  nodup := by
    refine (X.nodup.map Sum.inl_injective).append (Y.nodup.map Sum.inr_injective) ?_
    rw [List.disjoint_left]
    intro t h g
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,_,h⟩ := List.mem_map.mp g
    contradiction

def transport (X : Table α) (e : α ≃ β) : Table β where
  entries := X.entries.map e
  covers := fun b => List.mem_map.mpr ⟨_,X.covers (e.symm b),e.apply_symm_apply b⟩
  nodup := X.nodup.map e.injective

def asSet (X : Table α) : Finset α :=
  ⟨X.entries,Multiset.coe_nodup.mpr X.nodup⟩

theorem asSet_eq (X : Table α) [Fintype α] : X.asSet = Finset.univ :=
  Finset.eq_univ_of_forall X.covers

noncomputable def equiv (X : Table α) : Fin X.entries.length ≃ α :=
  Equiv.ofBijective X.entries.get
    ⟨fun _ _ h => X.nodup.get_inj_iff.mp h, fun a => List.mem_iff_get.mp (X.covers a)⟩

theorem length_eq (X : Table α) [Fintype α] : X.entries.length = Fintype.card α :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr X.equiv)

variable [DecidableEq α]

def layer (X : Table α) (r : ℕ) : List (Finset α) :=
  (List.sublistsLen r X.entries).map List.toFinset

theorem layer_val (X : Table α) (r : ℕ) :
    (↑((X.layer r).map Finset.val) : Multiset (Multiset α)) =
      Multiset.powersetCard r X.asSet.val := by
  rw [asSet,Multiset.powersetCard_coe,layer,List.map_map]
  apply congrArg Multiset.ofList
  apply List.map_congr_left
  intro l hl
  have hn := X.nodup.sublist (List.mem_sublistsLen.mp hl).1
  exact (List.toFinset_val l).trans (congrArg Multiset.ofList hn.dedup)

theorem layer_nodup (X : Table α) (r : ℕ) : (X.layer r).Nodup := by
  apply List.Nodup.of_map Finset.val
  rw [← Multiset.coe_nodup,layer_val]
  exact X.asSet.nodup.powersetCard

theorem mem_layer (X : Table α) (r : ℕ) (s : Finset α) :
    s ∈ X.layer r ↔ s.card = r := by
  have h : s.val ∈ Multiset.powersetCard r X.asSet.val ↔ s ∈ X.layer r := by
    rw [← layer_val, Multiset.mem_coe, List.mem_map]
    exact ⟨fun ⟨t,ht,eq⟩ => Finset.val_injective eq ▸ ht,fun hs => ⟨s,hs,rfl⟩⟩
  rw [← h,Multiset.mem_powersetCard]
  exact ⟨And.right,fun hs => ⟨Finset.val_le_iff.mpr (fun x _ => X.covers x),hs⟩⟩

def bounded (X : Table α) (k : ℕ) : List (Finset α) :=
  (List.range (k+1)).flatMap X.layer

theorem mem_bounded (X : Table α) (k : ℕ) (s : Finset α) :
    s ∈ X.bounded k ↔ s.card ≤ k := by
  simp [bounded,mem_layer,Nat.lt_succ_iff]

theorem bounded_nodup (X : Table α) (k : ℕ) : (X.bounded k).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun r _ => X.layer_nodup r,
    List.nodup_range.pairwise_of_forall_ne ?_⟩
  intro i _ j _ ne
  exact List.disjoint_left.mpr fun s hi hj =>
    ne (((X.mem_layer i s).mp hi).symm.trans ((X.mem_layer j s).mp hj))

def sets (X : Table α) (k : ℕ) : Table {s : Finset α // s.card ≤ k} where
  entries := (X.bounded k).pmap (fun s (hs : s.card ≤ k) => ⟨s,hs⟩)
    (fun s => (X.mem_bounded k s).mp)
  covers := fun s => List.mem_pmap.mpr ⟨s.val,(X.mem_bounded k s.val).mpr s.property,rfl⟩
  nodup := (X.bounded_nodup k).pmap (fun _ _ _ _ h => congrArg Subtype.val h)

end Table
end TriangleFree.Query

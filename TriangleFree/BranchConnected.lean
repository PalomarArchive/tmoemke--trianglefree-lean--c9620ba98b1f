-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchDistance

@[expose] public section

/-! Connect the route definition to ordinary connectivity of the induced
eligible subgraph. No path, extremizing word or order of pruning is input. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v : Fin n} {U V : Finset (Fin n)} {W B L : ℚ}

def Within (P : Model G β) (U : Finset (Fin n)) (i j : Fin n) : Prop :=
  i ∈ U ∧ j ∈ U ∧ P.Adj i j

def Via (P : Model G β) (U : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∃ V ⊆ U, ∃ W B L, P.Route i j V W B L

theorem Route.suffix_inside (p : P.Route i j V W B L) (sub : V ⊆ U) (hv : v ∈ V) :
    P.Via U v j := by
  induction p with
  | point i =>
    obtain rfl := mem_singleton.mp hv
    exact ⟨_,sub,_,_,_,.point _⟩
  | step h g out t ih =>
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨_,sub,_,_,_,.step h g out t⟩
    · exact ih (insert_subset_iff.mp sub).2 hv

theorem Via.extend (p : P.Via U j k) (s : P.Within U i j) : P.Via U i k := by
  obtain ⟨V,sub,_,_,_,r⟩ := p
  by_cases mem : i ∈ V
  · exact r.suffix_inside sub mem
  obtain ⟨hi,_,e,h,g⟩ := s
  exact ⟨_,insert_subset_iff.mpr ⟨hi,sub⟩,_,_,_,.step h g mem r⟩

theorem via_iff (h : Relation.EqvGen (P.Within U) i j) (v : Fin n) :
    P.Via U i v ↔ P.Via U j v := by
  induction h with
  | rel _ _ s =>
    exact ⟨fun p => p.extend ⟨s.2.1,s.1,s.2.2.symm⟩,fun p => p.extend s⟩
  | refl _ => exact Iff.rfl
  | trans _ _ _ _ _ a b => exact a.trans b
  | symm _ _ _ a => exact a.symm

theorem Route.within (r : P.Route i j V W B L) (sub : V ⊆ U) :
    Relation.EqvGen (P.Within U) i j := by
  induction r with
  | point => exact .refl _
  | @step i k j V _ _ _ e h g _ t ih =>
    obtain ⟨hi,sv⟩ := insert_subset_iff.mp sub
    exact .trans _ k _ (.rel _ _ ⟨hi,sv t.first,e,h,g⟩) (ih sv)

theorem tree_iff (P : Model G β) (U : Finset (Fin n)) :
    P.Tree U ↔ ∀ i ∈ U, ∀ j ∈ U, Relation.EqvGen (P.Within U) i j := by
  constructor
  · intro t i hi j hj
    obtain ⟨_,sub,_,_,_,r⟩ := t i hi j hj
    exact r.within sub
  · intro conn i hi j hj
    exact (via_iff (conn i hi j hj) j).mpr
      ⟨_,singleton_subset_iff.mpr hj,_,_,_,.point _⟩

theorem Ready.connected_subtree {k : ℕ} (h : P.Ready) (p : Tag.Encoding P.O k)
    (conn : ∀ i ∈ U, ∀ j ∈ U, Relation.EqvGen (P.Within U) i j) : P.SubtreeBound U :=
  h.encoded_subtree p ((P.tree_iff U).mpr conn)

end TriangleFree.Forest.Model

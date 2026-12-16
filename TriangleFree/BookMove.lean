-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubMove
public import TriangleFree.BookSlots

@[expose] public section

/-! Pairing slot arguments may change either or both endpoints.
Moving them one at a time gives a common bound for all four cases. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i j : Fin n} {U V S T : Finset (Fin n)}
    {d : Fin m} {own : Fin m → Fin n} {W B L W' B' L' : ℚ}

/-- Two paths with the same ends use the same vertices. Peel a leaf
of their union. It must be a common endpoint. -/
theorem Route.same_vertices (r : P.Route i j U W B L) (z : P.Route i j V W' B' L')
    (l : P.Laws) : U = V := by
  induction U using Finset.strongInductionOn generalizing i j V W B L W' B' L' with
  | _ U ih =>
    by_cases ij : i = j
    · rw [(r.single ij).1,(z.single ij).1]
    obtain ⟨k,hk,leaf⟩ := l.forest (U ∪ V) ⟨_,mem_union_left _ r.first⟩
    have peel : ∀ {p q : Fin n}, p = k → p ≠ q → P.Route p q U W B L →
        P.Route p q V W' B' L' → U = V := by
      intro p q eq ne left right
      subst k
      cases left with
      | point => exact (ne rfl).elim
      | @step p c q A _ _ _ e h g out left =>
        cases right with
        | point => exact (ne rfl).elim
        | @step p d q D _ _ _ f h' g' _ right =>
          have cd := leaf c (mem_union_left _ (mem_insert_of_mem left.first))
            d (mem_union_right _ (mem_insert_of_mem right.first)) ⟨e,h.symm,g⟩ ⟨f,h'.symm,g'⟩
          subst d
          rw [ih A (ssubset_insert out) left right]
    by_cases ki : k = i
    · exact peel ki.symm ij r z
    have kj : k = j := by
      rcases mem_union.mp hk with h|h
      · exact r.leaf_end h (fun u hu v hv => leaf u (mem_union_left _ hu) v (mem_union_left _ hv)) ki
      · exact z.leaf_end h (fun u hu v hv => leaf u (mem_union_right _ hu) v (mem_union_right _ hv)) ki
    exact peel kj.symm (Ne.symm ij) (r.reverse l) (z.reverse l)

variable {ι : Type} {A : Finset ι} {f h u : ι → Fin n} {tag : ι → Option (Fin m)}
    {g : ι → ℚ} {s t : ι} {pages : Fin m → Finset G.Page}

theorem BookSlots.hub (D : P.BookSlots T own a b A f h u tag g pages)
    (R : P.HubPlan S T a b d own) (hs : s ∈ A) : h s ∈ T := by
  rcases D.pay s hs with ⟨eq,_⟩|⟨eq,_⟩
  · rw [eq]
    exact (D.slot s hs).hub
  · rw [eq]
    exact R.sub R.second

theorem BookSlots.compare (D : P.BookSlots T own a b A f h u tag g pages)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hs : s ∈ A) (ht : t ∈ A) (r : P.Route (h s) (h t) U W B L)
    (z : P.Route (u s) (u t) V W' B' L') (su : U ⊆ T) (sv : V ⊆ T) :
    P.allowance T own a b (u s) (u t) V + (g s + g t) ≤
      P.allowance T own a b (h s) (h t) U + (P.face (tag s) + P.face (tag t)) := by
  obtain ⟨I,si,_,_,_,mid⟩ := R.tree (u s) (sv z.first) (h t) (su r.last)
  have first : P.allowance T own a b (u s) (h t) I + g s ≤
      P.allowance T own a b (h s) (h t) U + P.face (tag s) := by
    rcases D.pay s hs with ⟨eq,cost⟩|⟨old,new,cost⟩
    · rw [eq] at r ⊢
      rw [r.same_vertices mid l]
      exact add_le_add_right cost _
    · rw [old] at r ⊢
      rw [new] at mid ⊢
      linarith only [cost,R.move l ev r mid su si]
  have second : P.allowance T own a b (u s) (u t) V + g t ≤
      P.allowance T own a b (u s) (h t) I + P.face (tag t) := by
    rcases D.pay t ht with ⟨eq,cost⟩|⟨old,new,cost⟩
    · rw [eq] at mid ⊢
      rw [mid.same_vertices z l]
      exact add_le_add_right cost _
    · rw [old] at mid ⊢
      rw [new] at z ⊢
      linarith only [cost,R.move_right l ev mid z si sv]
  linarith only [first,second]

end TriangleFree.Forest.Model

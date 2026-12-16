-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchTree

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j u v : Fin n} {V : Finset (Fin n)} {W B L : ℚ}

/-- A leaf on a route, distinct from its first vertex, must be its last. -/
theorem Route.leaf_end (r : P.Route i j V W B L) (hv : v ∈ V)
    (leaf : ∀ a ∈ V, ∀ b ∈ V, P.Adj a v → P.Adj b v → a = b) (ne : v ≠ i) :
    v = j := by
  induction r with
  | point => exact mem_singleton.mp hv
  | @step i k j U _ _ _ e h ht hi t ih =>
    by_cases eq : v = k
    · subst v
      cases t with
      | point => rfl
      | @step k b _ T _ _ _ f g gt _ tail =>
        have hb : b ∈ insert k T := mem_insert_of_mem tail.first
        have ib := leaf i (mem_insert_self _ _) b (mem_insert_of_mem hb)
          ⟨e,h,ht⟩ ⟨f,g.symm,gt⟩
        exact (hi (ib.symm ▸ hb)).elim
    exact ih ((mem_insert.mp hv).resolve_left ne)
      (fun a ha b hb => leaf a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)) eq

/-- If the route omitted a common neighbor, extending it at either end
would give two routes with the same vertex set and no possible leaf. -/
theorem Route.middle (r : P.Route i j V W B L) (l : P.Laws) (ne : i ≠ j)
    (a : P.Adj i u) (b : P.Adj u j) : u ∈ V := by
  by_contra hu
  obtain ⟨v,hv,leaf⟩ := l.forest (insert u V) ⟨u,mem_insert_self _ _⟩
  have vu : v ≠ u := by
    rintro rfl
    exact ne (leaf i (mem_insert_of_mem r.first) j (mem_insert_of_mem r.last) a b.symm)
  obtain ⟨e,h,ht⟩ := a
  obtain ⟨f,g,gt⟩ := b
  have vj := (Route.step h.symm ht hu r).leaf_end hv leaf vu
  have vi := (Route.step g gt hu (r.reverse l)).leaf_end hv leaf vu
  exact ne (vi.symm.trans vj)

end TriangleFree.Forest.Model

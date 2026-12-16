-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ArgumentPeel

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}
variable {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    {f h u : ι → Fin n} {tag : ι → Option (Fin m)} {g : ι → ℚ} {s t : ι}
    {pages : Fin m → Finset G.Page} {q r : ι × ι}

/-- Remove the tree edges and every edge on a page meeting one of them. -/
noncomputable def removed (P : Model G β) (T : Finset (Fin n)) : Finset (Fin m) := by
  classical
  exact univ.filter (fun e => e ∈ P.treeEdges T ∨ ∃ K, P.Bundle T K ∧ e ∈ K.val)

theorem mem_removed : e ∈ P.removed T ↔ e ∈ P.treeEdges T ∨ ∃ K, P.Bundle T K ∧ e ∈ K.val := by
  classical
  simp [removed]

theorem removed_meets (P : Model G β) (T : Finset (Fin n)) : Meets G T (P.removed T) := by
  intro e he
  rcases mem_removed.mp he with ht|⟨K,⟨_,j,hj,h⟩,ek⟩
  · exact .inl (mem_treeEdges.mp ht).2.1
  obtain ⟨_,hi,hk⟩ := mem_treeEdges.mp h
  obtain ⟨w,r,s,hr,hs,eq⟩ := (G.links_edge j).spokes K hj
  simp only [eq,mem_insert,mem_singleton] at ek
  rcases ek with rfl|rfl|rfl
  · exact .inl hi
  · rcases hr with h'|h' <;> simp [h',hi]
  · rcases hs with h'|h' <;> simp [h',hk]

theorem blank_exterior (miss : Blank (P.removed T) x.1) : P.Exterior T x := by
  constructor
  · exact fun e he => miss e (mem_removed.mpr (.inl he))
  intro i j w _ hj hw e f g K H hk gf _
  have mem := edge_inside H.F gf hw hj
  exact miss e (mem_removed.mpr (.inr ⟨K,⟨hk,f,H.swap.mem,mem⟩,H.mem⟩))

/-- The actual edge to be restored in the two-slot argument. The empty
tag denotes an ordinary free slot. For a bonus the tag names the spoke
after moving it, and u is its new hub. -/
def Restores (P : Model G β) (T : Finset (Fin n)) (i u : Fin n)
    (tag : Option (Fin m)) : Prop :=
  (tag = none ∧ i = u ∧ u ∈ T) ∨ ∃ e f g K v, tag = some g ∧
    Frame K i u v e f g ∧ K ∈ P.T ∧ e ∈ P.treeEdges T ∧ i ∉ T

theorem Restores.hub {z : Option (Fin m)} (r : P.Restores T i j z) : j ∈ T := by
  rcases r with h|⟨e,_,_,_,_,_,H,_,he,_⟩
  · exact h.2.2
  exact ((link_treeEdges H.E (mem_treeEdges.mp he).1).mp he).1

noncomputable def face (P : Model G β) (z : Option (Fin m)) : ℚ :=
  match z with
  | none => 0
  | some g => P.w g

/-- Conditions on an argument list. The only possible change of hub is
a lone central spoke moved from b to a. Completed pages retain both
original hubs. No condition bounds the number assigned to a hub. -/
structure BookSlots (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (A : Finset ι) (f h u : ι → Fin n) (tag : ι → Option (Fin m))
    (g : ι → ℚ) (pages : Fin m → Finset G.Page) : Prop where
  fits : FitsTree T f A
  slot : ∀ s ∈ A, P.Restores T (f s) (u s) (tag s)
  unique : ∀ s ∈ A, ∀ t ∈ A, ∀ e, tag s = some e → tag t = some e → s = t
  pay : ∀ s ∈ A, (h s = u s ∧ g s ≤ P.face (tag s)) ∨
    (h s = b ∧ u s = a ∧ g s + (P.assigned T own a - P.rho a b) ≤ P.face (tag s))
  listed : ∀ e ∈ P.treeEdges T, ∀ K ∈ pages e, K ∈ P.T ∧ e ∈ K.val
  full : ∀ s ∈ A, ∀ t ∈ A, ∀ w ∉ T, ∀ i j e r z K, Frame K w i j e r z →
    K ∈ P.T → e ∈ P.treeEdges T → tag s = some r → tag t = some z →
    h s = u s ∧ h t = u t ∧ K ∈ pages e

end TriangleFree.Forest.Model

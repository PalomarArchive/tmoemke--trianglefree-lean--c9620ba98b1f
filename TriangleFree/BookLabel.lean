-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookSlots
public import TriangleFree.HubUnique
public import TriangleFree.HubHits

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

/-- The charge records both the edge and the page. Every non-base
edge of that page came from one of the two arguments. -/
def Label (tag : ι → Option (Fin m)) (s t : ι) (e : Fin m) (K : G.Page) : Prop :=
  ∀ c ∈ K.val, c ≠ e → tag s = some c ∨ tag t = some c

theorem BookSlots.once (D : P.BookSlots T own a b A f h u tag g pages)
    (pairs : Pairing A C) (hq : q ∈ C) (hr : r ∈ C) (ek : e ∈ K.val)
    (left : Label tag q.1 q.2 e K) (right : Label tag r.1 r.2 e K) : q = r := by
  obtain ⟨_,c,_,H,J,eq⟩ := (G.links_edge e).spokes K ek
  have ne := H.apart (G.links_edge e) J.ne.symm
  have hc : c ∈ K.val := by simp [eq]
  obtain ⟨h1,h2,_⟩ := pairs.ends hq
  obtain ⟨h3,h4,_⟩ := pairs.ends hr
  apply pairs.distinct hq hr
  rcases left c hc ne with x|x <;> rcases right c hc ne with y|y
  · exact .inl (D.unique _ h1 _ h3 _ x y)
  · exact .inr (.inl (D.unique _ h1 _ h4 _ x y))
  · exact .inr (.inr (.inl (D.unique _ h2 _ h3 _ x y)))
  · exact .inr (.inr (.inr (D.unique _ h2 _ h4 _ x y)))

omit [DecidableEq ι] in
theorem BookSlots.identify (D : P.BookSlots T own a b A f h u tag g pages)
    (hs : s ∈ A) (ht : t ∈ A)
    (origin : ∀ c ∈ P.removed T, x.1 c = true → tag s = some c ∨ tag t = some c)
    (leaf : P.LeafHit T x (u s) (u t) K) :
    ∃ e ∈ P.treeEdges T, G.Links e (h s) (h t) ∧ K ∈ pages e ∧ Label tag s t e K := by
  obtain ⟨hk,w,out,e,r,z,H,he,xr,xz⟩ := leaf
  have bundle : P.Bundle T K := ⟨hk,e,H.mem,he⟩
  have rr := origin r (mem_removed.mpr (.inr ⟨K,bundle,H.swap.mem⟩)) xr
  have zz := origin z (mem_removed.mpr (.inr ⟨K,bundle,H.turn.mem⟩)) xz
  have lab : Label tag s t e K := by
    intro c hc ne
    simp only [H.eq,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact rr
    · exact zz
  have neq := H.F.apart H.H H.E.ne.symm
  refine ⟨e,he,?_⟩
  rcases rr with sr|tr <;> rcases zz with sz|tz
  · exact (neq (Option.some.inj (sr.symm.trans sz))).elim
  · obtain ⟨sh,th,mem⟩ := D.full _ hs _ ht _ out _ _ _ _ _ _ H hk he sr tz
    exact ⟨by rw [sh,th]; exact H.E,mem,lab⟩
  · obtain ⟨th,sh,mem⟩ := D.full _ ht _ hs _ out _ _ _ _ _ _ H hk he tr sz
    exact ⟨by rw [sh,th]; exact H.E,mem,lab⟩
  · exact (neq (Option.some.inj (tr.symm.trans tz))).elim

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectBase
public import TriangleFree.BookNames
public import TriangleFree.BookRestrict
public import TriangleFree.TollExchange

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

/-- One independent book, before imposing any hub parity constraint. -/
abbrev Pick (G : Graph n m) := Bool × Finset G.Page × Finset G.Page

def PickOK (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (Z : Pick G) : Prop :=
  (∀ K ∈ Z.2.1 ∪ Z.2.2, P.LeafOn T e K) ∧
  Z.2.1.card + Z.1.toNat ≤ 2 ∧ Z.2.2.card + Z.1.toNat ≤ 2

noncomputable def pieceCount (G : Graph n m) (T : Finset (Fin n)) (e : Fin m)
    (Z : Pick G) (i : Fin n) : ℕ :=
  if i ∈ T then countAt G i e * Z.1.toNat + arm G i e Z.2.1 Z.2.2
  else tips e i Z.2.1 Z.2.2

noncomputable def pieceValue (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (Z : Pick G) : ℚ :=
  P.bookValue T own a b e Z.1 Z.2.1 Z.2.2

noncomputable def ledger (P : Model G β) (T : Finset (Fin n)) (e : Fin m) : Finset (Fin m) :=
  insert e (P.bookSpokes T (fun _ => true) e)

noncomputable def leaves (P : Model G β) (T : Finset (Fin n)) (e : Fin m) : Finset G.Page :=
  univ.filter (P.LeafOn T e)

omit [Fintype β] in
theorem mem_leaves : K ∈ P.leaves T e ↔ P.LeafOn T e K := by simp [leaves]

noncomputable def decodeBook (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (X : Word m) :
    Pick G :=
  (X e,P.fan T X e (G.edge e).1,P.fan T X e (G.edge e).2)

omit [Fintype β] in
theorem fan_from (link : G.Links e u v) :
    K ∈ P.fan T X e u ↔ P.LeafOn T e K ∧ X (spokeId e u K) = true := by
  constructor
  · intro hk
    obtain ⟨mem,w,out,f,g,H⟩ := fan_frame link (mem_union_left _ hk)
    refine ⟨⟨mem,w,out,?_⟩,by rw [H.spoke_id]; exact (H.fan_iff.mp hk).2.2⟩
    rcases link with h|h
    · rw [h]
      exact ⟨f,g,H⟩
    rw [h]
    exact ⟨g,f,H.flip⟩
  rintro ⟨⟨mem,w,out,f,g,H⟩,sel⟩
  rcases H.E.cases_ends link with ⟨eq,_⟩|⟨_,eq⟩
  · subst u
    exact H.fan_iff.mpr ⟨mem,out,by rwa [H.spoke_id] at sel⟩
  subst u
  exact H.flip.fan_iff.mpr ⟨mem,out,by rwa [H.flip.spoke_id] at sel⟩

omit [Fintype β] in
theorem LeafOn.ledger (leaf : P.LeafOn T e K) : K.val ⊆ P.ledger T e := by
  obtain ⟨hu,hv⟩ := leaf.all_fans
  obtain ⟨_,_,_,_,_,H⟩ := leaf
  have E := G.links_edge e
  intro t ht
  simp only [H.eq,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_bookSpokes.mpr ⟨_,_,E.symm,K,hv,H.flip.spoke_id.symm⟩)
  · exact mem_insert_of_mem (mem_bookSpokes.mpr ⟨_,_,E,K,hu,H.spoke_id.symm⟩)

omit [Fintype β] in
theorem LeafOn.unique_tip (h : P.LeafOn T e K) (j : P.LeafOn T e L)
    (eq : tipId e K = tipId e L) : K = L := by
  obtain ⟨_,_,_,_,_,H⟩ := h
  obtain ⟨_,_,_,_,_,J⟩ := j
  rw [H.tip_id,J.tip_id] at eq
  subst_vars
  exact Subtype.ext (by rw [H.eq,J.eq,H.F.unique J.F,H.H.unique J.H])

end TriangleFree.Forest.Model

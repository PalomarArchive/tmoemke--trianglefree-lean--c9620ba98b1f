-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleMarginal
public import TriangleFree.DoubleStar

@[expose] public section

/-! A width certificate in reverse elimination order. Each new vertex may
use an arbitrary earlier bag to hold its separator. Neither the number
of children at a bag nor the height of the tree is bounded. -/
namespace TriangleFree.Query
open Finset
open scoped Classical

inductive Layout (V : Type) [DecidableEq V] (k : ℕ) : (Finset V → Prop) → Prop
  | start : Layout V k (fun B => B = ∅)
  | attach {bags : Finset V → Prop} (prev : Layout V k bags) (v : V) (B : Finset V)
      (fresh : ∀ C, bags C → v ∉ C)
      (sep : ∃ C, bags C ∧ B ⊆ C) (small : B.card < k) :
      Layout V k (fun C => bags C ∨ C = insert v B)

variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype A] {k : ℕ}

theorem Layout.small {bags : Finset V → Prop} (L : Layout V k bags)
    (B : Finset V) (h : bags B) : B.card ≤ k := by
  induction L generalizing B with
  | start => subst B; simp
  | attach prev v C _ _ hc ih =>
    rcases h with old|rfl
    · exact ih B old
    · exact (card_insert_le _ _).trans hc

theorem Layout.empty {bags : Finset V → Prop} (L : Layout V k bags) : bags ∅ := by
  induction L with
  | start => rfl
  | attach _ _ _ _ _ _ ih => exact Or.inl ih

def stamp (B : Finset V) (f : V → A) : Finset (V × A) :=
  B.map ⟨fun v => (v,f v),fun _ _ h => (Prod.mk.inj h).1⟩

omit [DecidableEq V] [DecidableEq A] [Fintype A] in
@[simp] theorem stamp_card (B : Finset V) (f : V → A) : (stamp B f).card = B.card :=
  card_map _

omit [DecidableEq V] [DecidableEq A] [Fintype A] in
theorem stamp_mem {B : Finset V} (f : V → A) {v : V} (hv : v ∈ B) :
    (v,f v) ∈ stamp B f :=
  mem_map.mpr ⟨v,hv,rfl⟩

def SameOn (B : Finset V) (f g : V → A) : Prop := ∀ v ∈ B, f v = g v

omit [DecidableEq V] [DecidableEq A] [Fintype A] in
theorem SameOn.stamp_eq {B : Finset V} {f g : V → A} (h : SameOn B f g) :
    stamp B f = stamp B g := by
  ext p
  simp only [stamp, mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,Prod.ext rfl (h v hv).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,Prod.ext rfl (h v hv)⟩

omit [Fintype A] in
@[simp] theorem stamp_insert (v : V) (B : Finset V) (f : V → A) :
    stamp (insert v B) f = insert (v,f v) (stamp B f) := by
  rw [stamp, map_insert]
  rfl

omit [DecidableEq A] [Fintype A] in
theorem same_update {B : Finset V} {v : V} (hv : v ∉ B) (f : V → A) (a : A) :
    SameOn B (Function.update f v a) f := by
  intro u hu
  exact Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu)) _ _

omit [Fintype A] in
theorem stamp_update {B : Finset V} {v : V} (hv : v ∉ B) (f : V → A) (a : A) :
    stamp (insert v B) (Function.update f v a) = insert (v,a) (stamp B f) := by
  rw [stamp_insert, Function.update_self, (same_update hv f a).stamp_eq]

/-- Every assignment pattern on the given bag has its prescribed mass. -/
noncomputable def marg {Ω : Type} [Fintype Ω] (q : Ω → ℚ) (Y : Ω → V → A)
    (B : Finset V) (f : V → A) : ℚ :=
  ∑ o, if SameOn B (Y o) f then q o else 0

def Realizes {Ω : Type} [Fintype Ω] (P : Law V A k) (q : Ω → ℚ) (Y : Ω → V → A)
    (B : Finset V) : Prop := ∀ f, marg q Y B f = P.mass (stamp B f)

end TriangleFree.Query

namespace TriangleFree.Graph
variable {n m : ℕ} (G : Graph n m)

/-- A reverse elimination certificate with bags of cardinality at most k.
The neighborhoods of a vertex in the initial graph need not fit in a bag. -/
def WidthBelow (k : ℕ) : Prop :=
  ∃ bags, Query.Layout (Fin n) k bags ∧ (∀ v, ∃ B, bags B ∧ v ∈ B) ∧
    ∀ i, ∃ B, bags B ∧ (G.edge i).1 ∈ B ∧ (G.edge i).2 ∈ B

end TriangleFree.Graph

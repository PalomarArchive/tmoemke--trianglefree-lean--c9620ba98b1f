-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignAssign

@[expose] public section

/-!
Sign storage uses the order of local positions. The index depends only
on the two old and two new stars and can be evaluated by counting
positions preceding the given one. It is independent of every label.
-/
namespace TriangleFree.Graph
open DoubleWord Finset

abbrev Place (m : ℕ) := Bool × Fin (m + 2)

variable {n m : ℕ}

def starSlots (a : Star m) (b : Bool) : Word (m + 2) :=
  Fin.append (fun i => decide (i ∈ (if b then a.2.1 else a.1).val))
    (fun t : Fin 2 => if t = 0 then a.2.2.1 else a.2.2.2.1)

theorem starSlots_ordinary (a : Star m) (b : Bool) (i : Fin m) :
    starSlots a b (Fin.castAdd 2 i) = decide (i ∈ (if b then a.2.1 else a.1).val) :=
  Fin.append_left _ _ _

theorem starSlots_slack (a : Star m) (b : Bool) (t : Fin 2) :
    starSlots a b (Fin.natAdd m t) = if t = 0 then a.2.2.1 else a.2.2.2.1 :=
  Fin.append_right _ _ _

variable (G : Graph n m)

@[simp] theorem starSlots_encode {B : DoubleWord n m} (hB : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3) (v : Fin n) (b : Bool) :
    starSlots (G.encodeStar hB tags v) b = G.slots B b v := by
  cases b <;> simp [encodeStar, starSlots, starPart, slots, side, slot]

def present (X : Bool → Word (m + 2)) : Finset (Place m) :=
  univ.filter fun p => X p.1 p.2 = true

@[simp] theorem mem_present (X : Bool → Word (m + 2)) (p : Place m) :
    p ∈ present X ↔ X p.1 p.2 = true := by simp [present]

theorem present_four {B : DoubleWord n m} (hB : G.DoubleFeasible B) (v : Fin n) :
    (present (fun b => G.slots B b v)).card = 4 := by
  have eq : (present (fun b => G.slots B b v)).card =
      ∑ p : Place m, (G.slots B p.1 v p.2).toNat := by
    simp [Bool.toNat,present]
  rw [eq, Fintype.sum_prod_type, Fintype.sum_bool, G.slots_count hB, G.slots_count hB]

def indexKey (p : Place m) : ℕ := p.1.toNat * (m + 2) + p.2.val

theorem indexKey_inj : Function.Injective (indexKey (m := m)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  cases b <;> cases c <;> simp [indexKey, Fin.ext_iff] at h ⊢ <;> omega

def rankBefore (s : Finset (Place m)) (p : Place m) :=
  (s.filter fun q => indexKey q < indexKey p).card

theorem rank_lt {s : Finset (Place m)} {p : Place m} (hp : p ∈ s) :
    rankBefore s p < s.card := by
  refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (h hp)).2

theorem rank_mono {s : Finset (Place m)} {p q : Place m} (hp : p ∈ s)
    (lt : indexKey p < indexKey q) : rankBefore s p < rankBefore s q := by
  refine card_lt_card ⟨?_,fun h => ?_⟩
  · intro x hx
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,e.trans lt⟩
  · exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hp,lt⟩))).2

theorem rank_inj (s : Finset (Place m)) :
    Function.Injective (fun p : s => rankBefore s p.val) := by
  intro p q eq
  apply Subtype.ext
  apply indexKey_inj
  exact le_antisymm (le_of_not_gt fun h => (rank_mono q.property h).ne eq.symm)
    (le_of_not_gt fun h => (rank_mono p.property h).ne eq)

def getLabel (s : Finset (Place m)) (tag : Fin 8 → Fin 3) (p : Place m) : ℤ :=
  if p ∈ s then
    if h : rankBefore s p < 8 then (tag ⟨rankBefore s p,h⟩).val - (1 : ℤ) else 0
  else 0

def toLabel (z : ℤ) : Fin 3 := if z = -1 then 0 else if z = 1 then 2 else 1

theorem encodeLabels (s : Finset (Place m)) (small : s.card ≤ 8) (z : Place m → ℤ)
    (range : ∀ p, z p = 0 ∨ z p = 1 ∨ z p = -1)
    (off : ∀ p ∉ s, z p = 0) :
    ∃ tag : Fin 8 → Fin 3, ∀ p, getLabel s tag p = z p := by
  let k (p : s) : Fin 8 := ⟨rankBefore s p.val,(rank_lt p.property).trans_le small⟩
  have inj : Function.Injective k := fun _ _ e => rank_inj s (congrArg Fin.val e)
  let code (p : s) := toLabel (z p.val)
  let tag := Function.extend k code (fun _ => 1)
  refine ⟨tag,?_⟩
  intro p
  by_cases hp : p ∈ s
  · rw [getLabel, ite_eq_left hp, dite_eq_left ((rank_lt hp).trans_le small)]
    change (↑(tag (k ⟨p,hp⟩)).val : ℤ) - 1 = z p
    have eq : tag (k ⟨p,hp⟩) = toLabel (z p) := inj.extend_apply code _ _
    rw [eq]
    rcases range p with h | h | h <;> rw [h] <;> decide
  · simp [getLabel,hp,off p hp]

end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase

@[expose] public section

/-! Density inherited by subfamilies. Adjoining a vertex with at least
two neighbours cannot increase the defect of the active set. If all
active vertices have degree at least three, a tight seed is already full. -/
namespace TriangleFree.Turn
open Finset Graph.Visible
open scoped Classical
variable {α : Type} [DecidableEq α] {R : α → α → Prop}
    {A U S C : Finset α} {P : Paint α} {F : Family α}

theorem density_grow (sym : ∀ x y, R x y → R y x) (sub : U ⊆ S)
    (grow : ∀ V, U ⊆ V → ¬ S ⊆ V → ∃ x ∈ S, x ∉ V ∧ 2 ≤ (V.filter (R x)).card)
    (strict : ∀ x ∈ S, x ∉ U → 3 ≤ (S.filter (R x)).card)
    (off : ∀ x, ¬ R x x)
    (bound : mass R S S + 4 ≤ 4 * S.card) (rich : 4 * U.card ≤ mass R U U + 4) :
    S ⊆ U := by
  have aux (k : ℕ) (V : Finset α) (hk : S.card ≤ V.card + k) (uv : U ⊆ V) (vs : V ⊆ S)
      (hv : 4 * V.card ≤ mass R V V + 4) (lt : V ⊂ S) : False := by
    induction k generalizing V with
    | zero => have := card_lt_card lt; omega
    | succ k ih =>
      obtain ⟨x,hx,no,d⟩ := grow V uv lt.2
      have g := insert_mass sym V no
      have sz := card_insert_of_notMem no
      have ins := insert_subset hx vs
      by_cases eq : insert x V = S
      · have ge := strict x hx (fun h => no (uv h))
        rw [← eq, filter_insert, ite_eq_right (off x)] at ge
        have b := bound
        rw [← eq] at b
        omega
      exact ih (insert x V) (by omega) (uv.trans (subset_insert _ _)) ins (by omega)
        ⟨ins,fun h => eq (Subset.antisymm ins h)⟩
  by_contra hn
  exact aux S.card U (by omega) (Subset.refl _) sub rich ⟨sub,hn⟩

theorem Proper.rim_card (p : Proper P F) (x : α) (N : Finset α)
    (inN : ∀ y ∈ N, Edge F x y) : N.card ≤ 4 := by
  have cap (c : Bool) : (N.filter fun y => P x y = c).card ≤ 2 := by
    let V := N.filter fun y => P x y = c
    by_contra! h
    change 2 < V.card at h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
    have two : 1 < (V.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨b,hb,d,hd,ne⟩ := one_lt_card.mp two
    obtain ⟨ba,hb'⟩ := mem_erase.mp hb
    obtain ⟨da,hd'⟩ := mem_erase.mp hd
    obtain ⟨aN,ac⟩ := mem_filter.mp ha
    obtain ⟨bN,bc⟩ := mem_filter.mp hb'
    obtain ⟨dN,dc⟩ := mem_filter.mp hd'
    exact p.cap x a b d (inN a aN) (inN b bN) (inN d dN) ba.symm da.symm ne
      (ac.trans bc.symm) (ac.trans dc.symm)
  have sub : N ⊆ (N.filter fun y => P x y = true) ∪ (N.filter fun y => P x y = false) := by
    intro y hy
    cases h : P x y <;> simp [h,hy]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (cap true) (cap false)))

variable [Fintype α]

theorem turn_density (sparse : let S := component R A; mass (Link R A) S S + 4 ≤ 4*S.card)
    (reach : Reach R A C) (inside : C ⊆ U) (sub : U ⊆ component R A) :
    mass (Link R A) U U + 4 ≤ 4*U.card := by
  let S := component R A
  let L := Link R A
  have aux (k : ℕ) (V : Finset α) (hk : S.card ≤ V.card + k) (cv : C ⊆ V) (vs : V ⊆ S) :
      mass L V V + 4 ≤ 4*V.card := by
    induction k generalizing V with
    | zero =>
      have eq := eq_of_subset_of_card_le vs (show S.card ≤ V.card by omega)
      rw [eq]
      exact sparse
    | succ k ih =>
      by_cases done : S ⊆ V
      · rw [Subset.antisymm vs done]
        exact sparse
      obtain ⟨x,hx,no,d⟩ := next_site reach cv done
      have g := insert_mass (link_sym R A) V no
      have sz := card_insert_of_notMem no
      have bound := ih (insert x V) (by omega) (cv.trans (subset_insert _ _)) (insert_subset hx vs)
      unfold L at *
      omega
  exact aux S.card U (by omega) inside sub

theorem active_degree (F : Family α) (x : α) :
    ((F.biUnion id).filter (Edge F x)).card = (univ.filter (Edge F x)).card := by
  apply congrArg Finset.card
  ext y
  rw [mem_filter,mem_filter]
  refine ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  obtain ⟨_,B,hB,_,hy⟩ := h.2
  exact mem_biUnion.mpr ⟨B,hB,hy⟩

theorem active_density (sparse : let S := component R A; mass (Link R A) S S + 4 ≤ 4*S.card)
    (bad : Bad P F) (inside : ∀ B ∈ F, Reach R A B) :
    mass (Edge F) (F.biUnion id) (F.biUnion id) + 4 ≤ 4 * (F.biUnion id).card := by
  have nonempty : F.Nonempty := by
    by_contra! h
    apply bad.fail
    subst F
    exact ⟨fun _ _ _ => False,⟨fun _ => ⟨fun h => h,fun h => h.elim,fun h => h.elim⟩,
      fun _ _ _ h => h.elim⟩,by simp⟩
  obtain ⟨B,hB⟩ := nonempty
  have sub : F.biUnion id ⊆ component R A := by
    intro x hx
    obtain ⟨D,hD,xd⟩ := mem_biUnion.mp hx
    exact (inside D hD).sub xd
  refine le_trans (Nat.add_le_add_right ?_ 4) (turn_density sparse (inside B hB)
    (fun x hx => mem_biUnion.mpr ⟨B,hB,hx⟩) sub)
  apply sum_le_sum
  intro x _
  apply card_le_card
  intro y hy
  obtain ⟨v,d,C,hc,a,b⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨v,d,C,inside C hc,a,b⟩

theorem turn_wheel (sparse : let S := component R A; mass (Link R A) S S + 4 ≤ 4*S.card)
    (bad : Bad P F) (inside : ∀ B ∈ F, Reach R A B)
    (connected : ∀ U : Finset α, (∃ B ∈ F, B ⊆ U) → (¬ (F.biUnion id) ⊆ U) →
      ∃ x ∈ F.biUnion id, x ∉ U ∧ 2 ≤ (U.filter (Edge F x)).card)
    (high : ∀ x ∈ F.biUnion id, 3 ≤ (univ.filter (Edge F x)).card)
    (core : (∀ x y, Edge F x y → (univ.filter (Edge F x)).card = 4) ∨
      ∃ (x : α) (N : Finset α), (∀ y ∈ N, Edge F x y) ∧ 3 ≤ N.card ∧
        2*N.card ≤ mass (Edge F) N N ∧ ∃ a ∈ N, ∃ b ∈ N, {x,a,b} ∈ F) :
    ∃ (x : α) (N : Finset α), F.biUnion id = insert x N ∧ (∀ y ∈ N, Edge F x y) ∧
      3 ≤ N.card ∧ N.card ≤ 4 ∧ 2*N.card ≤ mass (Edge F) N N ∧
      ∃ a ∈ N, ∃ b ∈ N, {x,a,b} ∈ F := by
  have bound := active_density sparse bad inside
  rcases core with full | ⟨x,N,inN,three,thick,a,ha,b,hb,hF⟩
  · have eq : mass (Edge F) (F.biUnion id) (F.biUnion id) = 4 * (F.biUnion id).card := by
      calc
        _ = ∑ _x ∈ F.biUnion id, 4 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (high x hx))
          rw [active_degree,full x y (mem_filter.mp hy).2]
        _ = _ := by simp [Nat.mul_comm]
    omega
  · have sub : insert x N ⊆ F.biUnion id := by
      rw [insert_subset_iff]
      refine ⟨mem_biUnion.mpr ⟨_,hF,mem_insert_self ..⟩,fun y hy => ?_⟩
      obtain ⟨_,B,hB,_,yb⟩ := inN y hy
      exact mem_biUnion.mpr ⟨B,hB,yb⟩
    have rich : 4 * (insert x N).card ≤ mass (Edge F) (insert x N) (insert x N) + 4 := by
      have out : x ∉ N := fun hx => (inN x hx).1 rfl
      have grow := insert_mass (R := Edge F) (fun _ _ h => h.symm) N out
      rw [filter_eq_self.mpr inN] at grow
      rw [card_insert_of_notMem out]
      omega
    have cover : F.biUnion id ⊆ insert x N := by
      refine density_grow (fun _ _ h => h.symm) sub ?_ ?_ (fun _ h => h.1 rfl) bound rich
      · intro V uv missing
        have included : ({x,a,b} : Finset α) ⊆ insert x N := by
          intro y hy
          simp only [mem_insert,mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact mem_insert_self ..
          · exact mem_insert_of_mem ha
          · exact mem_insert_of_mem hb
        exact connected V ⟨_,hF,included.trans uv⟩ missing
      · intro y hy _
        rw [active_degree]
        exact high y hy
    exact ⟨x,N,Subset.antisymm cover sub,inN,three,bad.toProper.rim_card x N inN,thick,
      a,ha,b,hb,hF⟩

end TriangleFree.Turn

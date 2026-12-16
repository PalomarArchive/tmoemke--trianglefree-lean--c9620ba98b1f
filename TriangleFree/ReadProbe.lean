-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadBase

@[expose] public section

/-! A monotone set of requested vertices can grow with the answers.
Every question consumes a distinct vertex of the final request set. -/
namespace TriangleFree.Query.Probe
open Finset
open scoped Classical
variable {V A : Type} [DecidableEq V] [DecidableEq A]

noncomputable def readTo (D : Record V A → Finset V) :
    ℕ → Record V A → Probe V A (Record V A)
  | 0, s => .done s
  | d+1, s =>
    if h : ∃ v ∈ D s, ¬ ∃ a, (v,a) ∈ s then
      .ask h.choose (fun a => readTo D d (insert (h.choose,a) s))
    else .done s

theorem readTo_depth (D : Record V A → Finset V) (d : ℕ) (s : Record V A) :
    (readTo D d s).Within d := by
  induction d generalizing s with
  | zero => rw [readTo]; trivial
  | succ d ih =>
    rw [readTo]
    split
    · exact fun _ => ih _
    · trivial

theorem readTo_done {D : Record V A → Finset V} {d : ℕ} {s z : Record V A}
    (mono : Monotone D) (size : (D z).card ≤ d) (r : (readTo D d ∅).Reports s z) :
    s ⊆ z ∧ ∀ v ∈ D s, ∃ a, (v,a) ∈ s := by
  let seen (t : Record V A) := (D z).filter (fun v => ∃ a, (v,a) ∈ t)
  have aux (k : ℕ) (t : Record V A) (sub : t ⊆ z) (bound : (D z).card ≤ k + (seen t).card)
      (rep : (readTo D k t).Reports s z) : s ⊆ z ∧ ∀ v ∈ D s, ∃ a, (v,a) ∈ s := by
    induction k generalizing t with
    | zero =>
      rw [readTo,Reports] at rep
      subst t
      have eq : seen s = D z :=
        eq_of_subset_of_card_le (filter_subset _ _) (by simpa using bound)
      exact ⟨sub,fun v hv => (mem_filter.mp (show v ∈ seen s by rw [eq]; exact mono sub hv)).2⟩
    | succ k ih =>
      rw [readTo] at rep
      split at rep
      · rename_i h
        obtain ⟨a,ha,hr⟩ := rep
        have fresh := h.choose_spec
        have inc : seen t ⊂ seen (insert (h.choose,a) t) := by
          refine ⟨?_,fun back => fresh.2 (mem_filter.mp (back ?_)).2⟩
          · intro i hi
            obtain ⟨mem,b,hb⟩ := mem_filter.mp hi
            exact mem_filter.mpr ⟨mem,b,mem_insert_of_mem hb⟩
          exact mem_filter.mpr ⟨mono sub fresh.1,a,mem_insert_self ..⟩
        have lt := card_lt_card inc
        exact ih _ (insert_subset_iff.mpr ⟨ha,sub⟩) (by omega) hr
      · rename_i h
        rw [Reports] at rep
        subst t
        exact ⟨sub,fun v hv => by_contra fun missing => h ⟨v,hv,missing⟩⟩
  exact aux d ∅ (empty_subset _) (size.trans (Nat.le_add_right _ _)) r

theorem readTo_only {D : Record V A → Finset V} {d : ℕ} {s z : Record V A}
    (mono : Monotone D) (r : (readTo D d ∅).Reports s z) :
    ∀ p ∈ s, p.1 ∈ D s := by
  have aux (k : ℕ) (t : Record V A) (inside : ∀ p ∈ t, p.1 ∈ D t)
      (rep : (readTo D k t).Reports s z) : ∀ p ∈ s, p.1 ∈ D s := by
    induction k generalizing t with
    | zero =>
      rw [readTo,Reports] at rep
      exact rep ▸ inside
    | succ k ih =>
      rw [readTo] at rep
      split at rep
      · rename_i h
        obtain ⟨a,_,hr⟩ := rep
        refine ih _ ?_ hr
        intro p hp
        apply mono (subset_insert _ _)
        rcases mem_insert.mp hp with rfl|hp
        · exact h.choose_spec.1
        exact inside p hp
      · rw [Reports] at rep
        exact rep ▸ inside
  exact aux d ∅ (by simp) r

end TriangleFree.Query.Probe

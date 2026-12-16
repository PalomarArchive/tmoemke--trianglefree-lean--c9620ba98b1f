-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleFour

@[expose] public section

/-! A density-tight region containing any reachable triangle cannot grow
if every vertex outside it needs three incidences. -/
namespace TriangleFree.Graph.Visible

open scoped Classical

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {A B C : Finset α}

theorem Reach.transport {P : Finset α → Prop} (h : Reach R A B)
    (localStep : ∀ U V, Reach R A U → Reach R A V → 2 ≤ (U ∩ V).card → (P U ↔ P V)) :
    P A ↔ P B := by
  obtain ⟨k,T,t⟩ := h
  have move (i : ℕ) (hi : i ≤ k) : P A ↔ P (T i) := by
    induction i with
    | zero => rw [t.src]
    | succ i ih =>
      exact (ih (by omega)).trans (localStep _ _ ⟨i,T,t.truncate _ (by omega)⟩
        ⟨i+1,T,t.truncate _ hi⟩ (t.next _ hi))
  rw [← t.dst]
  exact move k le_rfl

variable [Fintype α]

theorem Reach.sub (h : Reach R A B) : B ⊆ component R A :=
  fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,B,h,hx⟩

theorem next_site (reach : Reach R A C) (inside : C ⊆ B)
    (missing : ¬component R A ⊆ B) :
    ∃ x ∈ component R A, x ∉ B ∧ 2 ≤ (B.filter (Link R A x)).card := by
  by_contra g
  have step (U V) (hv : Reach R A V) (s : 2 ≤ (U ∩ V).card) (h : U ⊆ B) : V ⊆ B := by
    intro x hx
    by_contra e
    apply g
    refine ⟨x,hv.sub hx,e,s.trans (Finset.card_le_card ?_)⟩
    intro y hy
    obtain ⟨u,v⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨h u,fun k => e (k.symm ▸ h u),V,hv,hx,v⟩
  have move (U V) (hu : Reach R A U) (hv : Reach R A V) (s : 2 ≤ (U ∩ V).card) :
      U ⊆ B ↔ V ⊆ B := ⟨step U V hv s,step V U hu (by rw [Finset.inter_comm]; exact s)⟩
  have first := (reach.transport (P := fun Y => Y ⊆ B) move).mpr inside
  apply missing
  intro x hx
  obtain ⟨V,h,hx⟩ := (Finset.mem_filter.mp hx).2
  exact (h.transport (P := fun Y => Y ⊆ B) move).mp first hx

omit [Fintype α] in
theorem insert_mass (sym : ∀ x y, R x y → R y x) (B : Finset α) {x : α} (e : x ∉ B) :
    mass R B B + 2 * (B.filter (R x)).card ≤ mass R (insert x B) (insert x B) := by
  have h : mass R (insert x B) B = (B.filter (R x)).card + mass R B B :=
    Finset.sum_insert e
  have u : mass R (insert x B) (insert x B) =
      ((insert x B).filter (R x)).card + mass R B (insert x B) := Finset.sum_insert e
  rw [mass_swap sym B (insert x B),h] at u
  have l : (B.filter (R x)).card ≤ ((insert x B).filter (R x)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  omega

theorem tight_closed {d : ℕ} (reach : Reach R A C) (inside : C ⊆ B)
    (sub : B ⊆ component R A) (rich : 4 * B.card ≤ mass (Link R A) B B + d)
    (tight : mass (Link R A) (component R A) (component R A) + d ≤ 4 * (component R A).card)
    (high : ∀ x ∈ component R A, x ∉ B → 3 ≤ ((component R A).filter (Link R A x)).card) :
    B = component R A := by
  let S := component R A
  let L := Link R A
  have aux (k : ℕ) (U : Finset α) (hk : S.card ≤ U.card + k) (bu : B ⊆ U) (us : U ⊆ S)
      (hu : 4 * U.card ≤ mass L U U + d) (lt : U ⊂ S) : False := by
    induction k generalizing U with
    | zero => have := Finset.card_lt_card lt; omega
    | succ k ih =>
      obtain ⟨x,hx,e,c⟩ := next_site reach (inside.trans bu) lt.2
      have m := insert_mass (link_sym R A) U e
      have a : (insert x U).card = U.card + 1 := Finset.card_insert_of_notMem e
      have s : insert x U ⊆ S := Finset.insert_subset hx us
      have f : 4 * (insert x U).card ≤ mass L (insert x U) (insert x U) + d := by
        unfold L at *
        omega
      by_cases eq : insert x U = S
      · have u : 3 ≤ (U.filter (Link R A x)).card := by
          have j : 3 ≤ (S.filter (Link R A x)).card := high _ hx (fun h => e (bu h))
          rw [← eq,Finset.filter_insert, ite_eq_right (show ¬Link R A x x from fun g => g.1 rfl)] at j
          exact j
        change mass L S S + d ≤ 4 * S.card at tight
        rw [← eq] at tight
        unfold L at *
        omega
      exact ih (insert x U) (by omega) (bu.trans (Finset.subset_insert _ _)) s f
        ⟨s,fun r => eq (Finset.Subset.antisymm s r)⟩
  by_contra e
  exact aux S.card B (by omega) (Finset.Subset.refl _) sub rich
    ⟨sub,fun h => e (Finset.Subset.antisymm sub h)⟩

theorem dense_closed (t : Tri R A) (inside : A ⊆ B) (sub : B ⊆ component R A)
    (rich : 4 * B.card ≤ mass (Link R A) B B + 4)
    (tight : mass (Link R A) (component R A) (component R A) + 4 = 4 * (component R A).card)
    (high : ∀ x ∈ component R A, 3 ≤ ((component R A).filter (Link R A x)).card) :
    B = component R A :=
  tight_closed t.refl inside sub rich tight.le (fun x hx _ => high x hx)

end TriangleFree.Graph.Visible

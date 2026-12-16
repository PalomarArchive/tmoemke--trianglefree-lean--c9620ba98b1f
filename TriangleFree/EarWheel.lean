-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarWheelRead

@[expose] public section

/-! Any exclusive two-coloring of a three- or four-spoke wheel in two
triangle-free 2-matchings admits a reflection which preserves the rim
degrees and changes a color. The wheel need not be induced. -/
namespace TriangleFree.Graph.Visible
open Finset
open scoped Classical

theorem wheel_swap {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {P Q : α → α → Bool} {E : α → α → Prop} {S : Finset α} {x : α} {p : Fin d → α}
    (A : Good P) (B : Good Q) (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (anti : ∀ a b, E a b → Q a b = !(P a b)) (lo : 3 ≤ d) (hi : d ≤ 4)
    (set : S = insert x (univ.image p)) (hub : ∀ i, E x (p i))
    (inj : Function.Injective p) (avoid : ∀ i, p i ≠ x)
    (rim : ∀ i j, E (p i) (p j) ↔ (i.val+1)%d = j.val ∨ (j.val+1)%d = i.val) :
    (∀ i, (S.filter (E (p i))).card = 3) ∧
      ∃ π : Equiv.Perm (Fin d),
        (∀ i j, E (p i) (p j) ↔ E (p (π i)) (p (π j))) ∧
        (∀ i, count P E S (p i) = count P E S (p (π i))) ∧
        ((∃ i, P x (p (π i)) ≠ P x (p i)) ∨
          ∃ i j, E (p i) (p j) ∧ P (p (π i)) (p (π j)) ≠ P (p i) (p j)) := by
  let r (i : Fin d) := P x (p i)
  let s (i : Fin d) := P (p i) (p (Wheel.succ i))
  have edge (i : Fin d) : E (p i) (p (Wheel.succ i)) := (rim _ _).mpr (.inl rfl)
  have read := Wheel.rim_degree sym lo hi set hub inj avoid rim A.sym
  have center := Wheel.hub_degree irr set hub inj P
  have valid : Wheel.Valid r s := by
    have hubs : count P E S x + count Q E S x = d :=
      (Wheel.exclusive anti S x).trans center.2
    have eq : count P E S x = ∑ i, (r i).toNat := center.1
    refine ⟨eq ▸ count_bound A E S x,?_,?_⟩
    · have h := count_bound B E S x
      omega
    intro i
    have deg : count P E S (p i) = Wheel.degree r s i := (read i).1
    have total : count P E S (p i) + count Q E S (p i) = 3 :=
      (Wheel.exclusive anti S _).trans (read i).2
    refine ⟨?_,deg ▸ count_bound A E S (p i),?_⟩
    · have h := count_bound B E S (p i)
      omega
    rintro ⟨a,b⟩
    cases t : r i with
    | true => exact A.safe _ _ _ t (a.symm.trans t) (b.symm.trans t)
    | false =>
      apply B.safe x (p i) (p (Wheel.succ i))
      · rw [anti _ _ (hub i),show P x (p i) = false from t]; rfl
      · rw [anti _ _ (hub _),show P x (p (Wheel.succ i)) = false from a.symm.trans t]; rfl
      · rw [anti _ _ (edge i),show P (p i) (p (Wheel.succ i)) = false from b.symm.trans t]; rfl
  obtain ⟨k,pres,changed⟩ := Wheel.reflects lo hi r s valid
  obtain ⟨inv,flip,adj⟩ := (Wheel.geometry lo hi).2 k
  let π : Equiv.Perm (Fin d) := ⟨Wheel.rev k,Wheel.rev k,inv,inv⟩
  refine ⟨fun i => (read i).2,π,?_,?_,?_⟩
  · intro i j
    rw [rim,rim]
    exact adj i j
  · exact fun i => (read i).1.trans ((pres i).trans (read (π i)).1.symm)
  · rcases changed with first | ⟨i,ne⟩
    · exact .inl first
    right
    refine ⟨i,Wheel.succ i,edge i,?_⟩
    unfold s at ne
    rw [flip,A.sym (p (Wheel.rev k (Wheel.succ i)))] at ne
    exact ne

end TriangleFree.Graph.Visible

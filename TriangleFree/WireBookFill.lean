-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireBookParity
public import TriangleFree.WireBookLoad

@[expose] public section

namespace TriangleFree.Wiring.BookPanel
open Finset
open scoped Classical
variable {n m : ℕ} (D : BookPanel n m)

theorem hub_count (A : Word (m+2)) (ok : ∀ j, A j = true → D.allowed j) :
    (∑ j, (A j).toNat) = (∑ e : ↥D.E, (A (Fin.castAdd 2 e.val)).toNat) +
      (∑ b : Fin 2, (A (Fin.natAdd m b)).toNat) := by
  rw [Fin.sum_univ_add]
  refine congrArg (· + (∑ b : Fin 2, (A (Fin.natAdd m b)).toNat)) ?_
  refine Eq.trans ?_ (sum_finset_coe (fun e => (A (Fin.castAdd 2 e)).toNat) D.E).symm
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  have off : A (Fin.castAdd 2 j) = false := by
    apply Bool.eq_false_iff.mpr
    intro active
    exact hj (by simpa only [allowed,Fin.append_left] using ok _ active)
  rw [off,Bool.toNat_false]

theorem parity {X : D.net.State} (h : D.net.Valid X) (i : ↥D.T) :
    Even ((∑ e : ↥D.E, (X (.inl e) (Fin.castAdd n i.val)).toNat) + D.slots X i) := by
  obtain ⟨_,hubs,wires⟩ := (D.valid_iff X).mp h
  obtain ⟨ok,ev⟩ := (mem_evenWords D.allowed _).mp (hubs i)
  rw [D.hub_count _ ok] at ev
  have eq (e : ↥D.E) :
      X (.inl e) (Fin.castAdd n i.val) = X (.inr i) (Fin.castAdd 2 e.val) := wires i e
  simp only [eq]
  exact ev

variable (B : ↥D.E → Word (n+n)) (U : ↥D.T → Word 2)

def hubWord (i : ↥D.T) : Word (m+2) :=
  Fin.append (fun e => if h : e ∈ D.E then B ⟨e,h⟩ (Fin.castAdd n i.val) else false) (U i)

def fillState : D.net.State :=
  fun i => Sum.rec (motive := fun i => Word (D.cell i).width) B (D.hubWord B U) i

theorem fill_book (e : ↥D.E) : D.fillState B U (.inl e) = B e := rfl

theorem fill_bit (i : ↥D.T) (b : Fin 2) :
    D.fillState B U (.inr i) (Fin.natAdd m b) = U i b := by
  change D.hubWord B U i (Fin.natAdd m b) = U i b
  rw [hubWord,Fin.append_right]

theorem fill_slots (i : ↥D.T) :
    D.slots (D.fillState B U) i = ∑ b, (U i b).toNat := by
  exact sum_congr rfl fun b _ => congrArg Bool.toNat (D.fill_bit B U i b)

theorem fill_valid (ok : ∀ e, B e ∈ D.S e)
    (even : ∀ i : ↥D.T, Even ((∑ e : ↥D.E, (B e (Fin.castAdd n i.val)).toNat) +
      (∑ b, (U i b).toNat))) : D.net.Valid (D.fillState B U) := by
  have eq (i : ↥D.T) (e : ↥D.E) :
      D.hubWord B U i (Fin.castAdd 2 e.val) = B e (Fin.castAdd n i.val) := by
    rw [hubWord,Fin.append_left,dite_eq_left e.property]
  refine (D.valid_iff _).mpr ⟨ok,?_,fun i e => (eq i e).symm⟩
  intro i
  have allowed (j) (hj : D.hubWord B U i j = true) : D.allowed j := by
    revert hj
    refine Fin.addCases ?_ ?_ j
    · intro e
      simp only [hubWord,Fin.append_left,allowed]
      split
      · exact fun _ => by assumption
      simp
    · intro b
      simp only [allowed,Fin.append_right,implies_true]
  apply (mem_evenWords D.allowed (D.hubWord B U i)).mpr
  refine ⟨allowed,?_⟩
  rw [D.hub_count _ allowed]
  simp only [eq]
  simpa only [hubWord,Fin.append_right] using even i

/-- The measured book words and the actual two occupied-slot labels
at each hub determine the entire assignment, including its padding. -/
theorem fill_unique {X : D.net.State} (h : D.net.Valid X)
    (books : ∀ e : ↥D.E, X (.inl e) = B e)
    (labels : ∀ (i : ↥D.T) (b : Fin 2), X (.inr i) (Fin.natAdd m b) = U i b) :
    X = D.fillState B U := by
  obtain ⟨_,hubs,wires⟩ := (D.valid_iff X).mp h
  funext k
  change ↥D.E ⊕ ↥D.T at k
  cases k with
  | inl e => exact books e
  | inr i =>
    change X (.inr i) = D.hubWord B U i
    funext j
    change Fin (m+2) at j
    refine Fin.addCases ?_ ?_ j
    · intro e
      rw [hubWord,Fin.append_left]
      split
      · rename_i he
        exact (wires i ⟨e,he⟩).symm.trans (congrFun (books ⟨e,he⟩) _)
      rename_i he
      apply Bool.eq_false_iff.mpr
      intro active
      have ok := ((mem_evenWords D.allowed _).mp (hubs i)).1 (Fin.castAdd 2 e) active
      exact he (by simpa only [allowed,Fin.append_left] using ok)
    · intro b
      rw [hubWord,Fin.append_right]
      exact labels i b

theorem fill (ok : ∀ e, B e ∈ D.S e) (u : Fin n → Fin 3)
    (even : ∀ i : ↥D.T, Even ((∑ e : ↥D.E, (B e (Fin.castAdd n i.val)).toNat) + (u i.val).val)) :
    ∃ X : D.net.State, D.net.Valid X ∧ (∀ e : ↥D.E, X (.inl e) = B e) ∧
      ∀ i : ↥D.T, D.slots X i = (u i.val).val := by
  let V (i : ↥D.T) : Word 2 := fun j => decide (j.val < (u i.val).val)
  have size (i : ↥D.T) : (∑ b, (V i b).toNat) = (u i.val).val := by
    rw [Fin.sum_univ_two]
    have eq : (u i.val).val = 0 ∨ (u i.val).val = 1 ∨ (u i.val).val = 2 := by omega
    rcases eq with h|h|h <;> simp [V,h]
  refine ⟨D.fillState B V,D.fill_valid B V ok ?_,D.fill_book B V,?_⟩
  · intro i
    rw [size]
    exact even i
  exact fun i => (D.fill_slots B V i).trans (size i)

end TriangleFree.Wiring.BookPanel

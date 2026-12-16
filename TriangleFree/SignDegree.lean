-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignGraph
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
Global edge identifiers and their local positions. The two slack edges
of each vertex have distinct identifiers but the same two endpoints.
The degree matrix counts a common edge twice.
-/
namespace TriangleFree.Graph
open DoubleWord Finset

abbrev DLink (n m : ℕ) := (Bool × Fin m) ⊕ (Fin n × Fin 2)
abbrev DSite (n : ℕ) := Bool × Fin n

variable {n m : ℕ} (G : Graph n m)

def linkAt (b : Bool) (v : Fin n) : Fin (m + 2) → DLink n m :=
  Fin.append (fun i => Sum.inl (b,i)) (fun t => Sum.inr (v,t))

theorem sum_links {A : Type*} [AddCommMonoid A]
    (a : DLink n m → A) (b : Bool) (v : Fin n)
    (other : ∀ b' i, b' ≠ b → a (.inl (b',i)) = 0)
    (elsewhere : ∀ v' t, v' ≠ v → a (.inr (v',t)) = 0) :
    ∑ c, a c = ∑ j, a (linkAt b v j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_eq_single_of_mem b (mem_univ _), sum_eq_single_of_mem v (mem_univ _),
    Fin.sum_univ_add]
  · simp only [linkAt,Fin.append_left,Fin.append_right]
  · intro w _ hw
    exact sum_eq_zero fun t _ => elsewhere w t hw
  · intro b' _ hb
    exact sum_eq_zero fun i _ => other b' i hb

def multiplicity (M N : DoubleWord n m) (b : Bool) (v : Fin n) (i : Fin (m + 2)) : ℕ :=
  (G.slots M b v i).toNat + (G.slots N b v i).toNat

def linkDegree (M N : DoubleWord n m) (e : DLink n m) (x : DSite n) : ℕ :=
  match e with
  | .inl (b,i) => if b = x.1 then G.multiplicity M N x.1 x.2 (Fin.castAdd 2 i) else 0
  | .inr (v,t) => if v = x.2 then G.multiplicity M N x.1 x.2 (Fin.natAdd m t) else 0

variable (M N : DoubleWord n m)

theorem ld_at (b : Bool) (v : Fin n) (i : Fin (m + 2)) :
    G.linkDegree M N (linkAt b v i) (b,v) = G.multiplicity M N b v i := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i <;>
    simp only [linkAt,Fin.append_left,Fin.append_right,linkDegree,ite_true]

theorem ld_odd (b : Bool) (v : Fin n) (i : Fin (m + 2)) :
    Odd (G.linkDegree M N (linkAt b v i) (b,v)) ↔ G.slots M b v i ≠ G.slots N b v i := by
  rw [G.ld_at, multiplicity, Nat.odd_iff]
  cases G.slots M b v i <;> cases G.slots N b v i <;> decide

theorem ld_col (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N) (x : DSite n) :
    ∑ e, G.linkDegree M N e x = 4 := by
  rcases x with ⟨b,v⟩
  rw [sum_links _ b v (fun _ _ h => by simp [linkDegree,h])
    (fun _ _ h => by simp [linkDegree,h])]
  simp only [G.ld_at,multiplicity,sum_add_distrib,G.slots_count hM,G.slots_count hN]

def ends (e : DLink n m) : DSite n × DSite n :=
  match e with
  | .inl (b,i) => ((b,(G.edge i).1),(b,(G.edge i).2))
  | .inr (v,_) => ((false,v),(true,v))

theorem ends_ne (e : DLink n m) : (G.ends e).1 ≠ (G.ends e).2 := by
  rcases e with ⟨b,i⟩ | ⟨v,t⟩
  · exact fun h => (G.ordered i).ne (congrArg Prod.snd h)
  · simp [ends]

theorem ld_equal (e : DLink n m) :
    G.linkDegree M N e (G.ends e).1 = G.linkDegree M N e (G.ends e).2 := by
  rcases e with ⟨b,i⟩ | ⟨v,t⟩
  · simp only [ends,linkDegree,ite_true,multiplicity,slots_left,slots_right]
  · simp only [ends,linkDegree,ite_true,multiplicity,slots_slack]

theorem ld_out (e : DLink n m) (x : DSite n)
    (hu : x ≠ (G.ends e).1) (hv : x ≠ (G.ends e).2) : G.linkDegree M N e x = 0 := by
  rcases x with ⟨a,u⟩
  rcases e with ⟨b,i⟩ | ⟨v,t⟩
  · by_cases eq : b = a
    · subst b
      have h₁ : (G.edge i).1 ≠ u := fun h => hu (congrArg (Prod.mk a) h.symm)
      have h₂ : (G.edge i).2 ≠ u := fun h => hv (congrArg (Prod.mk a) h.symm)
      simp [linkDegree,multiplicity,h₁,h₂]
    · simp [linkDegree,eq]
  · have ne : v ≠ u := by
      rintro rfl
      cases a
      · exact hu rfl
      · exact hv rfl
    simp [linkDegree,ne]

theorem ld_row (e : DLink n m) : Even (∑ x, G.linkDegree M N e x) := by
  have eq : ∑ x ∈ ({(G.ends e).1,(G.ends e).2} : Finset _), G.linkDegree M N e x =
      ∑ x, G.linkDegree M N e x := by
    refine sum_subset (subset_univ _) ?_
    intro x _ hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact G.ld_out M N e x hn.1 hn.2
  rw [← eq, sum_insert (by simpa using G.ends_ne e), sum_singleton, G.ld_equal]
  exact ⟨_,rfl⟩

end TriangleFree.Graph

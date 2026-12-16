-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCommonPlan

@[expose] public section

/-! Common edges are handled simultaneously before the pure instance.
A forced turn consumes only spokes meeting a touched vertex. These
incidences are unavailable in every triangle of the pure family. -/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P Q : Paint α}
  {x y z a b c : α} {r : Plan α}

namespace Common

theorem hits (p : Slim P F) (q : Slim Q F) (sz : ∀ A ∈ F, A.card = 3)
    (inc : ∀ x y, Edge F x y → P x y = true ∨ Q x y = true)
    {A : Finset α} (ha : A ∈ F) (out : A ∉ clean P Q F) : Hits (forced P Q F) A := by
  have neg : ¬∀ x ∈ A, ¬Touched P Q F x := fun h => out (mem_filter.mpr ⟨ha,h⟩)
  push Not at neg
  obtain ⟨x,hx,touch⟩ := neg
  have two : (A.erase x).card = 2 := by rw [card_erase_of_mem hx,sz A ha]
  obtain ⟨y,z,_,e⟩ := card_eq_two.mp two
  have eq : A = {x,y,z} := by rw [← e,insert_erase hx]
  subst A
  by_cases xy : Both P Q x y
  · have eq : ({x,y,z} : Finset α) = {z,x,y} := by rw [pair_comm y z,insert_comm x z]
    exact ⟨z,x,y,eq,covered_opposite p q sz inc (eq ▸ ha) xy⟩
  by_cases xz : Both P Q x z
  · have eq : ({x,y,z} : Finset α) = {y,x,z} := insert_comm _ _ _
    exact ⟨y,x,z,eq,covered_opposite p q sz inc (eq ▸ ha) xz⟩
  obtain ⟨a,b,c⟩ := distinct sz ha
  have ey := exclusive inc ⟨a,_,ha,by simp,by simp⟩ xy
  have ez := exclusive inc ⟨b,_,ha,by simp,by simp⟩ xz
  exact ⟨x,y,z,rfl,ha,ey,ez,opposed p q touch ey ez c,.inl touch⟩

theorem no_overlap (sz : ∀ A ∈ F, A.card = 3) (old : Uses P (clean P Q F) r)
    (g : r x a b) (h : forced P Q F x a c) : False := by
  have cold := (mem_filter.mp (old.good _ _ _ g).1).2
  rcases h.2.2.2.2 with touch|ac
  · exact cold x (by simp) touch
  · exact cold a (by simp)
      ⟨c,⟨(distinct sz h.1).2.2,_,h.1,by simp,by simp⟩,ac⟩

theorem extend (p : Slim P F) (q : Slim Q F) (sz : ∀ A ∈ F, A.card = 3)
    (old : Uses P (clean P Q F) r) :
    Uses P F (fun i j k => r i j k ∨ forced P Q F i j k) := by
  have f := uses p q sz
  constructor
  · intro x
    constructor
    · exact fun g => g.imp (old.pairs x).swap (f.pairs x).swap
    · exact fun g => g.elim (old.pairs x).free (f.pairs x).free
    · intro a b c u v
      rcases u with g|g <;> rcases v with h|h
      · exact (old.pairs x).unique g h
      · exact (no_overlap sz old g h).elim
      · exact (no_overlap sz old h g).elim
      · exact (f.pairs x).unique g h
  · rintro x y z (g|g)
    · exact ⟨(mem_filter.mp (old.good _ _ _ g).1).1,(old.good _ _ _ g).2⟩
    · exact f.good _ _ _ g

theorem clean_only (sz : ∀ A ∈ F, A.card = 3)
    (inc : ∀ x y, Edge F x y → P x y = true ∨ Q x y = true)
    (old : Uses P (clean P Q F) r) (g : r x y z) : P x y ≠ Q x y := by
  obtain ⟨t,c⟩ := mem_filter.mp (old.good _ _ _ g).1
  have e : Edge F x y := ⟨(distinct sz t).1,_,t,by simp,by simp⟩
  exact exclusive inc e (fun h => c x (by simp) ⟨y,e,h⟩)

end Common

open Common

theorem common_cover (p : Slim P F) (q : Slim Q F) (sz : ∀ A ∈ F, A.card = 3)
    (inc : ∀ x y, Edge F x y → P x y = true ∨ Q x y = true)
    (pure : ∀ D ⊆ F, Proper P D → Cover P D) :
    ∃ r : Plan α, Uses P F r ∧ (∀ A ∈ F, Hits r A) ∧
      (∀ x y z, r x y z → P x y ≠ Q x y ∧ P x z ≠ Q x z) := by
  obtain ⟨r,old,cover⟩ := pure _ (filter_subset _ _) (proper p q sz inc)
  refine ⟨_,Common.extend p q sz old,?_,?_⟩
  · intro A ha
    by_cases h : A ∈ clean P Q F
    · obtain ⟨i,j,k,eq,g⟩ := cover A h
      exact ⟨i,j,k,eq,.inl g⟩
    · obtain ⟨i,j,k,eq,g⟩ := hits p q sz inc ha h
      exact ⟨i,j,k,eq,.inr g⟩
  · rintro x y z (g|g)
    · exact ⟨clean_only sz inc old g,clean_only sz inc old ((old.pairs x).swap g)⟩
    · exact ⟨g.2.1,g.2.2.1⟩

end TriangleFree.Turn

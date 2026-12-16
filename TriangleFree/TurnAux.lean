-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnMotion
public import TriangleFree.WireRouteVerify

@[expose] public section

/-! Each unpriced twin port corresponds to one named star incidence.
The two slack edges use different positions at the same physical pair.
The twin reads the negative of the physical sign. -/
namespace TriangleFree.Graph
open Wiring Wiring.Panel Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {x y z : Transcript n m}
    {U V : Finset (Fin n)}

def auxData : (auxiliary G).Pin → Bool × Fin n × Fin (m+2)
  | ⟨.inl e,j⟩ =>
    (true,if j.val = 0 then (G.edge e).1 else (G.edge e).2,Fin.castAdd 2 e)
  | ⟨.inr (.inl v),j⟩ => (decide (j.val ≠ 0),v,Fin.natAdd m 0)
  | ⟨.inr (.inr v),j⟩ => (decide (j.val ≠ 0),v,Fin.natAdd m 1)

def auxPlace (p : (auxiliary G).Pin) : Fin (n+n) :=
  if (G.auxData p).1 then Fin.natAdd n (G.auxData p).2.1 else Fin.castAdd n (G.auxData p).2.1

theorem aux_site (p : (auxiliary G).Pin) :
    Layout.site (G.auxPlace p) = (G.auxData p).2.1 := by
  unfold auxPlace Layout.site
  split <;> simp only [Fin.addCases_right,Fin.addCases_left,id_eq]

theorem aux_outlet (p : (auxiliary G).Pin) :
    (auxiliary G).outlet p = some (G.auxPlace p) := by
  rcases p with ⟨e|v|w,j⟩ <;> change Fin 2 at j <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl

theorem aux_mem (p : (auxiliary G).Pin) :
    (G.auxData p).2.1 ∈ Layout.auxSites G p.1 := by
  rcases p with ⟨e|v|w,j⟩
  · change Fin 2 at j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_singleton_self _)
  · exact mem_singleton_self _
  · exact mem_singleton_self _

namespace TurnRule
variable {G} (R : G.TurnRule M)

noncomputable def auxIncidence (x : Transcript n m) (p : (auxiliary G).Pin) : ℚ :=
  (R.signs x (G.auxData p).2.1 (G.auxData p).1 (G.auxData p).2.2 : ℚ)

noncomputable def auxSignal (x : Transcript n m) (p : (auxiliary G).Pin) : ℚ :=
  -R.auxIncidence x p

theorem auxiliary_zero (i : (auxiliary G).I)
    (c : G.Completed M ∅ (Layout.auxSites G i) x z) (ok : G.Admissible M z) :
    ∑ j, R.auxSignal x ⟨i,j⟩ = 0 := by
  rcases i with e|v|v
  · have eq := R.signs_edge (i := e) ok c c (mem_union_left _ (mem_union_right _
      (mem_insert_self ..))) (mem_union_left _ (mem_union_right _
      (mem_insert_of_mem (mem_singleton_self _)))) true
    change (∑ j : Fin 2, R.auxSignal x ⟨.inl e,j⟩) = 0
    rw [Fin.sum_univ_two]
    change -(R.signs x (G.edge e).1 true (Fin.castAdd 2 e) : ℚ) +
      -(R.signs x (G.edge e).2 true (Fin.castAdd 2 e) : ℚ) = 0
    rw [eq,Int.cast_neg,neg_neg,add_neg_cancel]
  · change Fin n at v
    have hv : v ∈ G.centers M (reported x) ∅ (Layout.auxSites G (.inr (.inl v))) :=
      mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    change (∑ j : Fin 2, R.auxSignal x ⟨.inr (.inl v),j⟩) = 0
    rw [Fin.sum_univ_two]
    change -(R.signs x v false (Fin.natAdd m 0) : ℚ) +
      -(R.signs x v true (Fin.natAdd m 0) : ℚ) = 0
    rw [R.signs_vertical ok c c hv hv,Int.cast_neg,neg_neg,add_neg_cancel]
  · change Fin n at v
    have hv : v ∈ G.centers M (reported x) ∅ (Layout.auxSites G (.inr (.inr v))) :=
      mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    change (∑ j : Fin 2, R.auxSignal x ⟨.inr (.inr v),j⟩) = 0
    rw [Fin.sum_univ_two]
    change -(R.signs x v false (Fin.natAdd m 1) : ℚ) +
      -(R.signs x v true (Fin.natAdd m 1) : ℚ) = 0
    rw [R.signs_vertical ok c c hv hv,Int.cast_neg,neg_neg,add_neg_cancel]

theorem auxiliary_pair (p : (auxiliary G).Pin)
    (c : G.Completed M ∅ (Layout.auxSites G p.1) x z)
    (d : G.Completed M U V y z) (ok : G.Admissible M z)
    (hv : (G.auxData p).2.1 ∈ G.centers M (reported y) U V) :
    R.auxIncidence y p = -R.auxSignal x p := by
  have h : (G.auxData p).2.1 ∈ G.centers M (reported x) ∅ (Layout.auxSites G p.1) :=
    mem_union_left _ (mem_union_right _ (G.aux_mem p))
  rw [auxSignal,neg_neg,auxIncidence,auxIncidence,R.signs_same c ok h,R.signs_same d ok hv]

end TurnRule
end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageReplace

@[expose] public section

/-! Readiness alone does not force reservation exchange for arbitrary
occupancy. Here there are no ordinary edges. Each nonempty choice earns
one and uses both units at one vertex. This example makes no claim about
occupancy relations arising from an exchange valuation. -/
namespace TriangleFree.Forest
namespace Barrier

def graph : Graph 2 0 where
  edge := Fin.elim0
  ordered := fun i => Fin.elim0 i
  simple := fun i => Fin.elim0 i

def loads : Graph.Occupancy 2 (Option (Fin 2)) where
  load b v := if b = some v then 2 else 0
  score b := if b = none then 0 else 1
  nonneg _ _ := by split <;> norm_num
  empty := ⟨none, fun _ => by simp, by simp⟩

def P : Model graph (Option (Fin 2)) := ⟨loads,∅,0⟩

def pick (j : Fin 2) : Word 0 × Option (Fin 2) := (Graph.emptyWord,some j)

theorem score (x : Word 0 × Option (Fin 2)) : P.pay x = if x.2 = none then 0 else 1 := by
  simp [Model.pay,P,loads,value]

theorem score_le (x : Word 0 × Option (Fin 2)) : P.pay x ≤ 1 := by
  rw [score]
  split <;> norm_num

theorem pick_pay (j : Fin 2) : P.pay (pick j) = 1 := by simp [score,pick]

theorem deleted_pick {i j : Fin 2} (ne : i ≠ j) : P.Valid (del {i}) (pick j) := by
  refine ⟨by simp [P,Graph.Avoids],fun v => ?_⟩
  by_cases hv : v = i
  · norm_num [pick,P,loads,Graph.degree_empty,del,hv,ne.symm]
  · by_cases hj : j = v <;> norm_num [pick,P,loads,Graph.degree_empty,del,hv,hj,ne.symm]

theorem optimum : P.opt 0 = 1 := by
  obtain ⟨x,hx,px⟩ := P.opt_exists 0 (fun _ => by simp)
  have pay := P.pay_le (P.feasible_down (deleted_pick (i := 0) (j := 1) (by decide))
    (del_nonneg _))
  exact le_antisymm (px ▸ score_le x) ((pick_pay 1).symm.le.trans pay)

theorem ready : P.Ready := by
  refine ⟨by simp [Model.Indispensable,P],?_,fun e => Fin.elim0 e⟩
  intro i
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, i ≠ j := by
    by_cases h : i = 0
    · exact ⟨1,by subst i; decide⟩
    · exact ⟨0,h⟩
  refine ⟨pick j,P.valid_down (deleted_pick hj) ?_,(pick_pay j).trans optimum.symm⟩
  intro v
  by_cases h : v = i <;> norm_num [slot,del,h]

theorem both_positive {r : Vec 2} {x : Word 0 × Option (Fin 2)} (h : P.Valid r x)
    (pos : ∀ i, 0 < r i) : P.pay x = 0 := by
  rw [score]
  cases he : x.2 with
  | none => simp
  | some i =>
    have cap := h.2 i
    simp [P,loads,he,Graph.degree,value] at cap
    linarith [pos i]

theorem fails : ¬ P.Exchange := by
  intro ex
  have pos (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases ex.two (s := ∅) (i := 0) (j := 1) (by simp) (by simp) (by decide)
      (deleted_pick (j := 1) (by decide)) (deleted_pick (j := 0) (by decide)) with
    ⟨a,b,ha,_,hp,_⟩ | ⟨a,b,ha,hb,hp,_⟩
  · have zero := both_positive ha (fun i => by
      rcases pos i with rfl | rfl <;> norm_num [del])
    rw [pick_pay,pick_pay,zero] at hp
    linarith [score_le b]
  · have hr (i : Fin 2) : 0 < (del (n := 2) ∅ + slot (0 : Fin 2) + slot (1 : Fin 2)) i := by
      rcases pos i with rfl | rfl <;> norm_num [slot]
    rw [pick_pay,pick_pay,both_positive ha hr,both_positive hb hr] at hp
    norm_num at hp

end Barrier

theorem ready_not_exchange :
    ∃ (G : Graph 2 0) (P : Model G (Option (Fin 2))), P.Ready ∧ ¬ P.Exchange :=
  ⟨Barrier.graph, Barrier.P, Barrier.ready, Barrier.fails⟩

end TriangleFree.Forest

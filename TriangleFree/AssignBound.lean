-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AssignPath
public import TriangleFree.AssignPoint
public import TriangleFree.RebateTheorem

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}

theorem Assigns.safe (o : P.Assigns T a b own) (l : P.Laws) (ev : P.EvenExchange)
    (edge : G.Links d b a) (strong : P.Strong d) (ha : a ∈ T) (hb : b ∈ T)
    (tree : P.Tree T) (r : P.Route i j V W B L') (sub : V ⊆ T)
    (hx : P.Valid (holes T i j) x) (g : P.GoodPair x i j) :
    P.pay x ≤ P.opt (del T) + ((∑ v ∈ V, P.assigned T own v) - W) := by
  have ab : P.Adj a b := ⟨d,edge.symm,P.strong_eligible strong⟩
  have hi := sub r.first
  have hj := sub r.last
  by_cases ne : i = j
  · subst j
    obtain ⟨eq,eq'⟩ := r.single rfl
    rw [eq,eq',sum_singleton,sub_zero]
    apply o.point l ev ab ha hb tree hi hx
    rintro rfl
    exact tree.rebate_bound l ev edge strong hb r sub r.first
      (by rw [eq]; simpa using edge.ne) hx g
  have big := one_lt_card.mpr ⟨i,r.first,j,r.last,ne⟩
  have cost := o.cost l ev ab ha hb (r.isTree l) sub big
  have id := (r.exact_loss l).2.1
  split at cost
  · rename_i h
    have le := tree.rebate_bound l ev edge strong hb r sub h.1 h.2 hx g
    unfold extra at le
    linarith only [cost,id,le]
  · have le := (tree.settled l ev).safe i hi j hj x hx g
    unfold extra at le
    linarith only [cost,id,le]

theorem Route.adjacent (r : P.Route i j V W B L') (l : P.Laws) (a : P.Adj i j) :
    V = {i,j} := by
  cases r with
  | point => exact (a.ne rfl).elim
  | @step i p j V W B L e h good out tail =>
    have eq := (tail.head_tip l h good out).only j (mem_insert_of_mem tail.last) a
    obtain rfl := eq
    rw [(tail.single rfl).1]

theorem Assigns.hit (o : P.Assigns T a b own) (l : P.Laws) (ev : P.EvenExchange)
    (edge : G.Links d b a) (strong : P.Strong d) (ha : a ∈ T) (hb : b ∈ T)
    (tree : P.Tree T) (r : P.Route i j V W B L') (sub : V ⊆ T)
    (hx : P.Valid (holes T i j) x) (h : G.Links e i j) (good : P.Eligible e)
    (m : x.1 e = false) (hit : P.Hit x e K) :
    P.pay x ≤ P.opt (del T) + ((∑ v ∈ V, P.assigned T own v) - W) + P.pagePrice a b K := by
  have ab : P.Adj a b := ⟨d,edge.symm,P.strong_eligible strong⟩
  have big := one_lt_card.mpr ⟨i,r.first,j,r.last,h.ne⟩
  have cost := o.cost l ev ab ha hb (r.isTree l) sub big
  have id := (r.exact_loss l).2.1
  have le := (tree.settled l ev).hit i (sub r.first) j (sub r.last) x hx e h good m K hit
  unfold extra at le
  have nn := P.rebate_nonneg l.exchange l.sharedBound edge.symm (P.strong_eligible strong)
  unfold pagePrice
  split at cost
  · rename_i hv
    have inc : ∀ v, G.incidence v e = 1 ↔ v ∈ V := by
      intro v
      by_cases vi : v = i <;> simp [h.incidence,r.adjacent l ⟨e,h,good⟩,vi]
    have no := mt (inc b).mp hv.2
    have bi : b ≠ i := fun eq => hv.2 (eq.symm ▸ r.first)
    have bj : b ≠ j := fun eq => hv.2 (eq.symm ▸ r.last)
    have miss := hit.avoids_deleted no hx (by simp [holes,del,slot,hb,bi,bj])
    rw [ite_eq_left (show Touch G K a ∧ ¬ Touch G K b from
      ⟨⟨e,hit.2.1,(inc a).mpr hv.1⟩,miss⟩)]
    linarith only [le,id,cost]
  · split <;> linarith only [le,id,cost,nn]

end TriangleFree.Forest.Model

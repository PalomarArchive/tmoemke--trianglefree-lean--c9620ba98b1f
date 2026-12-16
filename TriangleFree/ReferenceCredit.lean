-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReferenceTight
public import TriangleFree.ReferenceChord

@[expose] public section

/-! When a square uses at least one centered page, the two page
charges exhaust the budget of the absent edge. The original complete
leaves need no bonus, and the base bit equals the number of such leaves. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {x : Word m × β}

theorem HubPlan.square_charge (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (off : x.1 e = false)
    (same : P.fan T x.1 e (G.edge e).1 = P.fan T x.1 e (G.edge e).2)
    (two : (P.routed T x.1 e ∪ P.fan T x.1 e (G.edge e).1).card = 2)
    (pos : (P.routed T x.1 e).Nonempty) :
    (∑ K ∈ P.routed T x.1 e ∪ P.fan T x.1 e (G.edge e).1, P.pagePrice a b K) =
      P.budget a b e := by
  let A := P.routed T x.1 e
  let U := P.fan T x.1 e (G.edge e).1
  have ok : ∀ K ∈ A ∪ U, K ∈ P.T ∧ e ∈ K.val := by
    intro K hk
    rcases mem_union.mp hk with h|h
    · obtain ⟨ch,ek⟩ := mem_routed.mp h
      exact ⟨(mem_chords.mp ch).1,ek⟩
    · obtain ⟨m,_,_,_,_,_,H,_⟩ := mem_fan.mp h
      exact ⟨m,H.mem⟩
  apply le_antisymm
  · have le := R.page_sum l ev he (A ∪ U) ok
    change (A ∪ U).card = 2 at two
    norm_num [two] at le
    exact le
  have disj : Disjoint A U := by
    refine disjoint_left.mpr fun K hk hu => ?_
    exact disjoint_left.mp (P.chords_disjoint_fan T x.1 e (G.edge e).1) (mem_routed.mp hk).1 hu
  have count : A.card + U.card = 2 := (card_union_of_disjoint disj).symm.trans two
  have nonzero : 0 < A.card := card_pos.mpr pos
  let p := decide (A.card = 1)
  have parity : p.toNat = U.card := by
    by_cases h : A.card = 1
    · simp [p,h,show U.card = 1 by omega]
    · simp [p,h,show U.card = 0 by omega]
  have fit : P.BookFits T x.1 e p U U := by
    rw [BookFits,← same,off]
    change ValidBook false A.card U U p U U
    refine ⟨rfl,rfl,by omega,by omega,?_,?_⟩ <;>
      rw [Nat.even_iff,Bool.toNat_false] <;> omega
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  have le := R.reference_upper l ev hx px assign he p U U fit
  rw [R.routed_charge l ev hx px he off assign,off,bookValue,bookPay,spokePay,oldSpokes,← same] at le
  change _ ≤ ∑ K ∈ A ∪ U, P.pagePrice a b K
  rw [sum_union disj]
  have cases : A.card = 1 ∨ A.card = 2 := by omega
  rcases cases with h|h
  · have hp : p = true := by simp [p,h]
    norm_num [hp,bit,show (P.routed T x.1 e).card = 1 from h] at le
    linarith only [le]
  · have hp : p = false := by simp [p,h]
    have empty : U = ∅ := card_eq_zero.mp (by omega)
    rw [empty,sum_empty]
    norm_num [hp,bit,show (P.routed T x.1 e).card = 2 from h] at le
    linarith only [le]

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareGain
public import TriangleFree.ReferenceCase

@[expose] public section

/-! The reference optimum receives precisely the charges allocated
to each book. For an absent partner with a routed chord, all active
pages together exhaust its budget. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {x : Word m × β} {pay : G.Page → Fin m}

theorem HubPlan.old_active (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (off : x.1 e = false) (pos : (P.routed T x.1 e).Nonempty) :
    let A := P.routed T x.1 e
    let U := P.fan T x.1 e (G.edge e).1
    (A ∪ U).card ≤ 2 ∧ (∑ K ∈ A ∪ U, P.pagePrice a b K) = P.budget a b e := by
  let A := P.routed T x.1 e
  let U := P.fan T x.1 e (G.edge e).1
  by_cases sh : P.Shared e
  · obtain ⟨_,empty|⟨two,_,total⟩⟩ := R.absent_shared l ev hx px he off sh
    · obtain ⟨K,hk⟩ := pos
      have mem : K ∈ A ∪ U := mem_union_left _ hk
      exact (notMem_empty K (empty ▸ mem)).elim
    exact ⟨two.le,total pos⟩
  obtain ⟨K,hk⟩ := pos
  obtain ⟨ch,ek⟩ := mem_routed.mp hk
  have one : A ∪ U = {K} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_union_left _ hk))
    intro L hl
    have mem : L ∈ P.T ∧ e ∈ L.val := by
      rcases mem_union.mp hl with ha|hu
      · obtain ⟨cl,el⟩ := mem_routed.mp ha
        exact ⟨(mem_chords.mp cl).1,el⟩
      obtain ⟨ml,_,_,_,_,_,H,_⟩ := mem_fan.mp hu
      exact ⟨ml,H.mem⟩
    exact mem_singleton.mpr (by_contra fun ne =>
      sh ⟨L,mem.1,K,(mem_chords.mp ch).1,ne,mem.2,ek⟩)
  change (A ∪ U).card ≤ 2 ∧ (∑ L ∈ A ∪ U, P.pagePrice a b L) = P.budget a b e
  rw [one,card_singleton,sum_singleton]
  exact ⟨by decide,R.absent_private l ev hx px he off sh hk⟩

theorem HubPlan.old_credit (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (assign : P.Allocates T x.1 pay) :
    P.credit T a b e x.1 = ∑ K ∈ P.charged T x.1 pay e, P.pagePrice a b K := by
  cases on : x.1 e with
  | true =>
    have empty : P.charged T x.1 pay e = ∅ := by
      refine eq_empty_of_forall_notMem fun K hk => ?_
      obtain ⟨ch,eq⟩ := mem_charged.mp hk
      have miss := (assign K ch).2.2.1
      rw [eq,on] at miss
      contradiction
    have none := (optimal_avoid hx T).no_full (G.links_edge e) he on
    have small := R.present l ev hx px he on
    have cases : (P.routed T x.1 e).card = 0 ∨ (P.routed T x.1 e).card = 1 := by omega
    rcases cases with h|h <;> norm_num [credit,empty,on,h,none,bit,Nat.odd_iff]
  | false =>
    rw [R.routed_charge l ev hx px he on assign]
    rcases (P.routed T x.1 e).eq_empty_or_nonempty with empty|pos
    · norm_num [credit,on,empty,bit,Nat.odd_iff]
    obtain ⟨count,total⟩ := R.old_active l ev hx px he on pos
    have same := R.equal_fans l ev hx px he on (G.links_edge e)
    have disj : Disjoint (P.routed T x.1 e) (P.fan T x.1 e (G.edge e).1) := by
      refine disjoint_left.mpr fun K hk hu => ?_
      exact disjoint_left.mp (P.chords_disjoint_fan T x.1 e (G.edge e).1) (mem_routed.mp hk).1 hu
    rw [card_union_of_disjoint disj] at count
    rw [sum_union disj] at total
    have nonzero := card_pos.mpr pos
    have cases : (P.routed T x.1 e).card = 1 ∨ (P.routed T x.1 e).card = 2 := by omega
    rcases cases with h|h
    · have room : (P.fan T x.1 e (G.edge e).1).card + 1 ≤ 2 := by omega
      norm_num [credit,on,h,← same,bit,Nat.odd_iff,room]
      linarith only [total]
    · have nil : P.fan T x.1 e (G.edge e).1 = ∅ := card_eq_zero.mp (by omega)
      rw [nil,sum_empty,add_zero] at total
      norm_num [credit,on,h,← same,nil,bit,Nat.odd_iff]
      linarith only [total]

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RebateStep

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}

theorem Laws.both_marks (l : P.Laws) (edge : G.Links d b a) (strong : P.Strong d)
    (pos : 0 < P.rebate a b) : P.Mark a b ∧ P.Mark b a := by
  have adj : P.Adj a b := ⟨d,edge.symm,P.strong_eligible strong⟩
  constructor
  · by_contra no
    have par : P.Parent a b := ⟨(l.marked adj).resolve_left no,no⟩
    rw [P.rebate_symm] at pos
    exact pos.ne' ((l.prices par edge).2.2.2.2 strong)
  · by_contra no
    have par : P.Parent b a := ⟨(l.marked adj).resolve_right no,no⟩
    exact pos.ne' ((l.prices par edge.symm).2.2.2.2 strong)

theorem Tip.near_split (t : P.Tip U k p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (edge : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (hb : b ∈ U) (kb : k ≠ b) (ih : P.Deduction (U.erase k) a b)
    (hi : i ∈ U) (hj : j ∈ U) (ki : k ≠ i) (kj : k ≠ j)
    (ai : P.rho a i = P.z a) (aj : P.rho a j = P.z a) (ij : P.rho i j = P.z a)
    (ap : P.rho a p = P.z a) (higher : p = a ∨ P.z a < P.z p)
    (hx : P.Valid (holes U i k) x) (hy : P.Valid (holes U j k) y)
    (mx : Missing G x.1 i k) (my : Missing G y.1 j k)
    (disj : ∀ s, G.incidence k s = 1 → bit (x.1 s) + bit (y.1 s) ≤ 1) :
    P.extra U x i k + P.extra U y j k ≤ P.q e - P.rebate a b := by
  rcases l.near_detour ai aj ij ap higher with ⟨ip,pi⟩|⟨jp,pj⟩|⟨rfl,rfl,rfl⟩
  · have g := GoodPair.of_missing mx (P := P) (fun h => ip (t.only i hi h.symm))
    linarith only [t.deduct_right l ev tree hi ki ih ap ai pi hx g,
      t.missing_bound l ev tree hj hy my]
  · have g := GoodPair.of_missing my (P := P) (fun h => jp (t.only j hj h.symm))
    linarith only [t.deduct_right l ev tree hj kj ih ap aj pj hy g,
      t.missing_bound l ev tree hi hx mx]
  · exact t.hub_split l ev tree edge strong pos hb kb ih hx hy mx my disj

theorem Tip.exterior (t : P.Tip U k p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (edge : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (ha : a ∈ U) (hb : b ∈ U) (kb : k ≠ b) (ih : P.Deduction (U.erase k) a b)
    (hi : i ∈ U) (hj : j ∈ U) (ki : k ≠ i) (kj : k ≠ j)
    (ai : P.rho a i = P.z a) (aj : P.rho a j = P.z a) (ij : P.rho i j = P.z a)
    (hx : P.Valid (holes U i j) x) (g : P.GoodPair x i j) :
    P.extra U x i j ≤ -P.rebate a b := by
  by_contra! bad
  obtain ⟨u,v,hu,hv,mu,mv,disj,gap⟩ := t.rebate_split l ev tree hi hj ki kj hx g _ bad
    (ih i (mem_erase.mpr ⟨ki.symm,hi⟩) j (mem_erase.mpr ⟨kj.symm,hj⟩) ai aj ij)
  obtain ⟨ab,ba⟩ := l.both_marks edge strong pos
  rcases tree.sides l ab ba ha hb t.parent with ⟨ap,higher⟩|⟨far,high⟩
  · have bound := t.near_split l ev tree edge strong pos hb kb ih hi hj ki kj ai aj ij
      ap higher hu hv mu mv disj
    have cmp := P.rho_min l.exchange l.slack i p j
    rw [P.rho_symm p j] at cmp
    have ip := P.rho_le l.exchange l.slack p i
    have jp := P.rho_le l.exchange l.slack p j
    rw [P.rho_symm p i] at ip
    rw [P.rho_symm p j] at jp
    rcases min_choice (P.rho i p) (P.rho j p) with eq|eq <;>
      linarith only [cmp,ip,jp,eq,gap,bad,bound]
  · have low := ba.2
    rw [P.rho_symm b a] at low
    have dist := l.far_detour edge.symm (P.strong_eligible strong) low ai aj ij far high
    have s := tree.settled l ev
    have bound := t.combine l hi hj (fun z hz => s.safe z hz k t.mem)
      (s.hit p t.parent k t.mem) hu hv mu mv disj
    linarith only [gap,bad,dist,bound]

end TriangleFree.Forest.Model

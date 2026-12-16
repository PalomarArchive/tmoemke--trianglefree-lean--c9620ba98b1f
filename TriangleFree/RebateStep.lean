-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RebateRepeat
public import TriangleFree.RebateSide
public import TriangleFree.RebateSplit
public import TriangleFree.RebateDetour

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}

/-- The three equalities let induction track the position of a pair
relative to the central edge without choosing a path after each exchange. -/
def Deduction (P : Model G β) (U : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, P.rho a i = P.z a → P.rho a j = P.z a → P.rho i j = P.z a →
    ∀ x, P.Valid (holes U i j) x → P.GoodPair x i j → P.extra U x i j ≤ -P.rebate a b

theorem Tip.missing_bound (t : P.Tip U k p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (hi : i ∈ U) (hx : P.Valid (holes U i k) x) (m : Missing G x.1 i k) :
    P.extra U x i k ≤ P.q e := by
  have s := tree.settled l ev
  rcases t.classify hi hx m with g|⟨rfl,K,hit⟩
  · exact (s.safe i hi k t.mem x hx g).trans t.good.1.le
  · exact (s.hit i hi k t.mem x hx e t.link.symm t.good (m e t.link.symm) K hit).trans
      (t.good.2 K hit.1 hit.2.1)

theorem Tip.deduct (t : P.Tip U k p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (hi : i ∈ U) (ki : k ≠ i) (ih : P.Deduction (U.erase k) a b)
    (ap : P.rho a p = P.z a) (ai : P.rho a i = P.z a) (pi : P.rho p i = P.z a)
    (hx : P.Valid (holes U k i) x) (g : P.GoodPair x k i) :
    P.extra U x k i ≤ -P.rebate a b := by
  obtain ⟨y,hy,gy,eq⟩ := t.move_extra l ev tree hi ki hx g
  rw [eq]
  exact ih p (mem_erase.mpr ⟨t.link.ne.symm,t.parent⟩) i (mem_erase.mpr ⟨ki.symm,hi⟩)
    ap ai pi y hy gy

theorem Tip.deduct_right (t : P.Tip U k p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (hi : i ∈ U) (ki : k ≠ i) (ih : P.Deduction (U.erase k) a b)
    (ap : P.rho a p = P.z a) (ai : P.rho a i = P.z a) (pi : P.rho p i = P.z a)
    (hx : P.Valid (holes U i k) x) (g : P.GoodPair x i k) :
    P.extra U x i k ≤ -P.rebate a b := by
  rw [extra_symm]
  rw [holes_symm] at hx
  exact t.deduct l ev tree hi ki ih ap ai pi hx g.symm

theorem Tip.hub_split (t : P.Tip U k a e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (ba : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (hb : b ∈ U) (kb : k ≠ b) (ih : P.Deduction (U.erase k) a b)
    (hx : P.Valid (holes U a k) x) (hy : P.Valid (holes U a k) y)
    (mx : Missing G x.1 a k) (my : Missing G y.1 a k)
    (disj : ∀ s, G.incidence k s = 1 → bit (x.1 s) + bit (y.1 s) ≤ 1) :
    P.extra U x a k + P.extra U y a k ≤ P.q e - P.rebate a b := by

  have aa := P.rho_self a
  have hi := t.parent
  have ka := t.link.ne
  rcases t.classify hi hx mx with g|⟨_,K,H⟩
  · linarith only [t.deduct_right l ev tree hi ka ih aa aa aa hx g,
      t.missing_bound l ev tree hi hy my]
  rcases t.classify hi hy my with g|⟨_,L,J⟩
  · linarith only [t.deduct_right l ev tree hi ka ih aa aa aa hy g,
      t.missing_bound l ev tree hi hx mx]
  have s := (tree.settled l ev).hit a hi k t.mem
  linarith only [t.repeat_charge l ev ba strong pos hb kb hx hy H J disj,
    s x hx e t.link.symm t.good (mx e t.link.symm) K H,
    s y hy e t.link.symm t.good (my e t.link.symm) L J]

end TriangleFree.Forest.Model

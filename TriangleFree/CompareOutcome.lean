-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookTerminal
public import TriangleFree.CompareReaders
public import TriangleFree.CompareTrails
public import TriangleFree.CreditBound

@[expose] public section

/-! A sufficient certificate at the remaining comparison step. There is
no hypothesis about replacement, termination, laminar duality, or any
larger query budget. Building the readers and credits is still required. -/
namespace TriangleFree.Graph
open Query Forest Finset
open scoped Classical
variable {n m k d : ℕ} {G : Graph n m} {M : Word m}

/-- All reader equalities in this certificate concern at most 2d
answers, including on affine gates of unbounded arity. -/
structure BookComparison (G : Graph n m) (M : Word m) (w : Vec m)
    (L : Law (Fin n) (Star m) k) (d : ℕ) (budget : 3*d ≤ k) where
  gates : ℕ
  arity : ℕ
  W : Dual.Wires gates arity
  S : Dual.Domain gates arity
  F : Dual.Table gates arity ℚ
  A : Dual.Assignment gates arity
  exchange : ∀ v, Exchange (S v) (F v)
  feasible : Dual.Feasible W S A
  optimal : ∀ B, Dual.Feasible W S B → Dual.eval B F ≤ Dual.eval A F
  C : Type
  Ω : Type
  [finiteC : Fintype C]
  [inhabitedC : Nonempty C]
  [finiteΩ : Fintype Ω]
  [decEq : DecidableEq Ω]
  readers : Probe.Readers W L d C Ω
  price : Fin gates → ℚ
  data : ∀ v, (readers.observe budget).Witness S A F price v ∨
    PairMass.AffineGate W S A F (readers.observe budget).length price v
  pays : dot w (gain (G.starSpec (G.Screen M)) M L.mass) ≤ ∑ v, price v

theorem BookComparison.nonpos {w : Vec m} {L : Law (Fin n) (Star m) k} {budget : 3*d ≤ k}
    (c : G.BookComparison M w L d budget) :
    dot w (gain (G.starSpec (G.Screen M)) M L.mass) ≤ 0 := by
  let := c.finiteC
  let := c.inhabitedC
  let := c.finiteΩ
  let := c.decEq
  exact c.pays.trans ((c.readers.observe budget).bound c.exchange
    (Search.resolve_of_continuation c.exchange c.feasible
      (Search.finish_after_first c.exchange c.feasible)) c.feasible c.optimal c.data)

def ComparesBooks (G : Graph n m) (M : Word m) (k d : ℕ) (budget : 3*d ≤ k) : Prop :=
  ∀ (w : Vec m) (T : Finset G.Page) (B : Stage n) (r : ℕ)
    (rep : (Model.mk (vacuous n) T w).Replacement B.model),
    G.Critical k M w → T.Nonempty → (Model.mk (vacuous n) T w).Ready → G.PricedForest M w T →
    Stage.BookPath (Stage.atGraph G w T) B r rep →
    ∀ L : Law (Fin n) (Star m) k, Sound (G.starSpec (G.Screen M)) L →
      Nonempty (G.BookComparison M w L d budget)

theorem exact_from_books (hm : G.Feasible M) (hk : 3 ≤ k) {budget : 3*d ≤ k}
    (data : G.ComparesBooks M k d budget) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) := by
  have full : Exact G.family M (G.cone M (G.system k M)) := by
    apply (G.exact_iff_no_violation hm hk).mpr
    rintro ⟨w,L,h,sound,pos⟩
    obtain ⟨T,B,r,rep,ne,ready,forest,path,_⟩ := h.book_terminal
    obtain ⟨cert⟩ := data w T B r rep h ne ready forest path L sound
    exact pos.not_ge cert.nonpos
  have result := G.profile_exact_of_system hm (by omega : 0 < k) full
  exact ⟨full,(G.profile_exact_iff hm hk).mp result,result⟩

end TriangleFree.Graph

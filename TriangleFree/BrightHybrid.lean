-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightPayment
public import TriangleFree.DarkPayment
public import TriangleFree.DarkTransfer

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

/-- The test applies at a fixed tree edge and a fixed hybrid, whether
it was obtained from an open collection of trails or a closed trail. -/
def HybridTest (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (agree : TipTest n m) (J : Fin n → Fin m → Fin m → Prop) (e : Fin m) (X : Word m) :=
  if tint M N e = true then P.BrightTest T M N agree J e X else P.DarkTest T M N agree e X

/-- One affine bound pays the chosen charges and net transfers for
any tested hybrid of an arbitrary tree edge, with no case restriction. -/
theorem HubPlan.hybrid_offer (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (hn : G.Feasible N) (e : ↥(P.treeEdges T)) (small : (P.litPages x.1 N e.val).card ≤ 2)
    (turns : P.BookTurns T x.1 N (P.wordChoice T N) J) (agree : TipTest n m) :
    P.Offer T a b e.val x.1 N
      ((∑ K ∈ P.charged T N (P.darkChoice T x.1 N) e.val, P.pagePrice a b K) +
       (∑ j, P.transfer T a b x.1 N agree (.inl e) j))
      (P.HybridTest T x.1 N agree J e.val) := by
  by_cases live : tint x.1 N e.val = true
  · rw [transfer_live l e live,← add_assoc]
    unfold HybridTest
    simp only [live,↓reduceIte]
    exact R.bright_payment l ev e.property hx px hn live small turns
  have off : x.1 e.val = false ∧ N e.val = false := by simpa [tint] using live
  rw [transfer_missing l e off.1 off.2,← add_sub_assoc,← sub_eq_add_neg]
  unfold HybridTest
  simp only [live]
  exact R.dark_payment l ev e.property hx px off.1 off.2 hn.1 (R.wordChoice_allocates l ev hn)

end TriangleFree.Forest.Model

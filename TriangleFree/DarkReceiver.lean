-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightHybrid

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {agree : TipTest n m} {J : TipTest n m}
variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

omit he in
/-- At a red receiver the entire hybrid test follows from one
separation. No deleted join needs to be restored in the test. -/
theorem HubPlan.red_test
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (send : P.RedSend T x.1 N agree g e K)
    (mix : ∀ i, X i = x.1 i ∨ X i = N i)
    (room : P.LocalRoom T e X) (sep : X e = false → X (P.chordOf T K) = true) :
    P.HybridTest T x.1 N agree J e X := by
  have on := send.2.2.2.2.2.1
  have live : tint x.1 N e = true := Bool.or_eq_true_iff.mpr (.inl on)
  rw [HybridTest,ite_eq_left live]
  have only := R.red_singleton l ev hx px send
  refine ⟨mix,fun _ => room,?_,?_,?_⟩
  · intro f L also
    have mem : L ∈ P.imports (P.RedSend T x.1 N agree) e := mem_filter.mpr ⟨also.1,f,also⟩
    obtain rfl := mem_singleton.mp (only ▸ mem : L ∈ ({K} : Finset G.Page))
    exact sep
  · intro f L blue
    exact (Bool.false_ne_true (blue.2.2.2.2.2.1.symm.trans on)).elim
  intro empty
  rw [only] at empty
  exact ((singleton_nonempty _).ne_empty empty).elim

end TriangleFree.Forest.Model

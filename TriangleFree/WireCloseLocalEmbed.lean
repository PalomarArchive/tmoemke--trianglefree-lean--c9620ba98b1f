-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCloseLocalHub
public import TriangleFree.WireDouble
public import TriangleFree.WireGateRead
public import TriangleFree.WireTreePrice

@[expose] public section

namespace TriangleFree.Wiring.BookPanel
open Finset
open scoped Classical
variable {n m k r : ℕ} (Q : BookPanel n m)

/-- The hub's paid slots retain their exact labels. Unused positions
remain private even after the surrounding panel is closed. -/
structure HubAt (i : ↥Q.T) (A : Q.net.State) (P : Panel k) (v : P.I) (X : P.State) : Prop where
  cell : P.cell v = Q.cell (.inr i)
  privateLoc : ∀ e : Fin m, e ∉ Q.E → P.loc v (Q.coordinate cell (Fin.castAdd 2 e)) = none
  dead : ∀ e : Fin m, e ∉ Q.E →
    P.mate ⟨v,Q.coordinate cell (Fin.castAdd 2 e)⟩ = ⟨v,Q.coordinate cell (Fin.castAdd 2 e)⟩
  slots : ∀ b : Fin 2, X v (Q.slotPort cell b) = A (.inr i) (Fin.natAdd m b)

theorem hubAt (i : ↥Q.T) (A : Q.net.State) : Q.HubAt i A Q.net (.inr i) A := by
  refine ⟨rfl,?_,?_,fun b => rfl⟩
  · intro e _
    change Q.loc (.inr i) (Fin.castAdd 2 e) = none
    simp [loc]
  intro e he
  exact (Q.mate_in i e).trans (dite_eq_right he)

namespace HubAt
variable {Q} {i : ↥Q.T} {A : Q.net.State} {P : Panel k} {v : P.I} {X : P.State}
    (h : Q.HubAt i A P v X)
include h

theorem left (R : Panel k) (Y : R.State) :
    Q.HubAt i A (P.join R) (.inl v) (P.pair R X Y) :=
  ⟨h.cell,h.privateLoc,fun e he => congrArg (P.leftPin R) (h.dead e he),h.slots⟩

theorem right (R : Panel k) (Y : R.State) :
    Q.HubAt i A (R.join P) (.inr v) (R.pair P Y X) :=
  ⟨h.cell,h.privateLoc,fun e he => congrArg (R.rightPin P) (h.dead e he),h.slots⟩

theorem lift : Q.HubAt i A P.liftLeft v X := by
  refine ⟨h.cell,?_,h.dead,h.slots⟩
  intro e he
  exact congrArg (Option.map (Fin.castAdd k)) (h.privateLoc e he)

theorem mirror (G : Graph k r) (M : Word r) :
    Q.HubAt i A (P.doubled G) (.inl v) (P.mirror G M X) :=
  h.lift.left _ _

theorem close : Q.HubAt i A P.close (.inl v) (P.closeState X) := by
  refine ⟨h.cell,fun _ _ => rfl,?_,h.slots⟩
  intro e he
  let p : P.Pin := ⟨v,Q.coordinate h.cell (Fin.castAdd 2 e)⟩
  change P.closeMate (P.originalPin p) = P.originalPin p
  have noneAt : P.outlet p = none := h.privateLoc e he
  rw [P.closeMate_original,noneAt]
  exact congrArg P.originalPin (h.dead e he)

theorem count : (∑ b, bit (X v (Q.slotPort h.cell b))) = (Q.slots A i : ℚ) := by
  rw [BookPanel.slots,Nat.cast_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [h.slots]
  cases A (.inr i) (Fin.natAdd m b) <;> simp [bit]

end HubAt
end TriangleFree.Wiring.BookPanel

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring
open scoped Classical
variable {n m k g r : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {T : Finset (Fin n)} {own : Fin m → Fin n}
    {J : P.BookGates T own a b} {i : ↥T} {A : J.panel.State} {M : Word m}
    {Q : Panel k} {v : Q.I} {X : Q.State}
    {H : Graph g r} {N : Word r} {w : Vec r} (D : Q.Charts H N w)

/-- The hub ledger is paid by any ordering of the two new slots
realizing the original occupied count, even after embedding. -/
theorem Reads.hub_local (read : J.Reads M A) (atHub : J.grid.HubAt i A Q v X)
    (ref : Q.Valid X) (seen : ∀ b, D.see v ⟨v,J.grid.slotPort atHub.cell b⟩)
    (changes : ∀ x, D.Valid v x → ∃ (Y : Word m) (u : Word 2),
      (∀ b, |D.signal v x ⟨v,J.grid.slotPort atHub.cell b⟩| =
        |bit (u b) - bit (A (.inr i) (Fin.natAdd m b))|) ∧
      (∑ b, bit (u b)) = (P.occupied T Y i.val : ℚ) ∧
      D.credit v x ≤ P.hubLinear T own i.val Y - P.hubLinear T own i.val M) :
    D.Local X v := by
  refine D.hub_local J.grid atHub.cell (ref.1 v) atHub.dead seen ?_
  intro x hx
  obtain ⟨Y,u,size,count,pay⟩ := changes x hx
  refine ⟨u,fun b => by rw [atHub.slots]; exact size b,?_⟩
  have load : (J.grid.slots A i : ℚ) = (P.occupied T M i.val : ℚ) :=
    (J.grid.load_hub A i).symm.trans (read.load i.val)
  rw [atHub.count,load,count,mul_sub]
  exact pay

end TriangleFree.Forest.Model.BookGates

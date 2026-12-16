-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveGlobal
public import TriangleFree.LiveSplit
public import TriangleFree.LiveBare
public import TriangleFree.LiveRecoverStack

@[expose] public section

/-!
Numerical bound for a surviving stack, without assumptions on the
size or separation of the real prices. Only the expansion rule needs
to supply a replay. All forward moves preserve an existing one.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P : Position W D K} {ok : Position W D K → Family n m → Prop}

def Stacked (X : Position W D K) := ∃ (P : Position W D K) (i : ℕ), P.Bare ∧ P.Stack X i

theorem Bare.stacked (h : P.Bare) : P.Stacked := ⟨P,0,h,.start⟩

theorem Stacked.extend (h : X.Stacked) (path : X.PaidPath Y) : Y.Stacked := by
  obtain ⟨P,i,base,st⟩ := h
  obtain ⟨j,tail⟩ := path.stack
  exact ⟨P,_,base,st.append tail⟩

theorem Stacked.bound (h : X.Stacked) : X.H.card ≤ n*m := by
  obtain ⟨P,i,base,st⟩ := h
  rw [st.accounting.2,base.empty,Finset.card_empty,Nat.zero_add]
  exact st.length

theorem Iterations.segments (hist : Iterations ok P X j l i k)
    (replay : ∀ V, ok V V.H → V.Stacked) :
    k ≤ (n*m/2)*(n*m+1)*(n*m+1)*width n m := by
  obtain ⟨phases,runs,count,steps⟩ := hist.bound (fun V h => (replay V h).bound)
  apply steps.trans
  apply Nat.mul_le_mul_right
  have max : j ≤ n*m/2 := by omega
  have le := runs.trans (Nat.mul_le_mul_right (n*m+1) max)
  have both := Nat.mul_le_mul_right (n*m+1) le
  rw [Nat.mul_succ l] at both
  exact (Nat.add_le_add_right count l).trans both

end TriangleFree.Search.Position

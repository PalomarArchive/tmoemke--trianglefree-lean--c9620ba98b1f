-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompilePlan
public import TriangleFree.WirePadLinear
public import TriangleFree.WirePadTrails

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Charts
variable (D : P.Charts G M w)

/-- Read an existing pin when present, and use the specified default on
a dummy coordinate of the common arity. -/
noncomputable def onPin {α : Type} (P : Panel k) (p : Port P.gates P.arity)
    (f : P.Pin → α) (d : α) : α :=
  if h : ∃ q, P.port q = p then f h.choose else d

theorem onPin_port {α : Type} (p : P.Pin) (f : P.Pin → α) (d : α) :
    onPin P (P.port p) f d = f p := by
  have h : ∃ q, P.port q = P.port p := ⟨p,rfl⟩
  rw [onPin,dite_eq_left h,P.port_injective h.choose_spec]

theorem onPin_off {α : Type} {p : Port P.gates P.arity} (h : ¬∃ q, P.port q = p)
    (f : P.Pin → α) (d : α) : onPin P p f d = d := by rw [onPin,dite_eq_right h]

def parts (v : P.I) (a b : Fin P.arity) (x : Transcript n m) : ℚ :=
  if ha : a.val < (P.cell v).width then
    if hb : b.val < (P.cell v).width then D.part v ⟨a.val,ha⟩ ⟨b.val,hb⟩ x else 0
  else 0

variable [Nonempty P.I] {X : P.State} (hx : P.Valid X)
    (best : ∀ Y, P.Valid Y → P.score Y ≤ P.score X)

noncomputable def uniform : G.ChartPlan M w P.gates P.arity where
  inhabited := Nonempty.map P.index inferInstance
  W := P.wires
  S := P.domain
  F := P.table
  A := P.encode X
  exchange := P.exchange
  feasible := P.encode_feasible hx
  optimal := (P.compile_optimal hx best).2.2.1
  B v := D.B (P.index.symm v)
  C v := D.C (P.index.symm v)
  bd _ := D.bd _
  see v := univ.filter (fun p => onPin P p (D.see (P.index.symm v)) True)
  signal v x p := onPin P p (D.signal (P.index.symm v) x) 0
  reader p := onPin P p (P.index ∘ D.reader) p.1
  part v := D.parts (P.index.symm v)
  coeff v := D.coeff (P.index.symm v)
  total e := (Equiv.sum_comp P.index.symm (fun i => D.coeff i e)).trans (D.total e)
  cover _ := D.cover _
  credit v := D.credit (P.index.symm v)
  transfer i j := D.transfer (P.index.symm i) (P.index.symm j)

theorem sees (i : P.I) (x z : Transcript n m) :
    (D.uniform hx best).Sees (P.index i) x z ↔ D.Sees i x z := by
  simp only [ChartPlan.Sees,uniform,Equiv.symm_apply_apply,Sees]

theorem valid (i : P.I) (x : Transcript n m) :
    (D.uniform hx best).Valid (P.index i) x ↔ D.Valid i x := by
  simp only [ChartPlan.Valid,D.sees hx best,Valid]

theorem reader_port (p : P.Pin) :
    (D.uniform hx best).reader (P.port p) = P.index (D.reader p) := onPin_port p _ _

theorem signal_port (i : P.I) (x : Transcript n m) (p : P.Pin) :
    (D.uniform hx best).signal (P.index i) x (P.port p) = D.signal i x p := by
  simp only [uniform,onPin_port,Equiv.symm_apply_apply]

theorem signal_padding (v : Fin P.gates) (x : Transcript n m)
    {p : Port P.gates P.arity} (h : ¬∃ q, P.port q = p) :
    (D.uniform hx best).signal v x p = 0 := onPin_off h _ _

theorem see_port (i : P.I) (p : P.Pin) :
    P.port p ∈ (D.uniform hx best).see (P.index i) ↔ D.see i p := by
  simp only [uniform,onPin_port,Equiv.symm_apply_apply,mem_filter,mem_univ,true_and]

theorem sees_all {i : P.I} (all : ∀ j, D.see i ⟨i,j⟩) (a : Fin P.arity) :
    (P.index i,a) ∈ (D.uniform hx best).see (P.index i) := by
  by_cases ha : a.val < (P.cell i).width
  · exact (D.see_port hx best i ⟨i,⟨a.val,ha⟩⟩).mpr (all _)
  exact mem_filter.mpr ⟨mem_univ _,(onPin_off (mt (P.port_iff i a).mp ha) _ True).mpr trivial⟩

end Charts
end TriangleFree.Wiring.Panel

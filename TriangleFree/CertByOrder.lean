-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertChronicle
public import TriangleFree.HeightOrderPath

@[expose] public section

/-!
A replay keeps the original gate forest while the order of its rows
can change. Insertion appends a row at height zero. Price motion will
only have to change the order within a level of positive height.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual HeightOrder

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y : Position W D K} {f : Fin n → GateTrack m} {R : List (Row n m)}
    {T : X.L.Round k} {r : Port n m} {q : Port n m → ℝ} {A : Assignment n m}
    {c : Port n m → Bool}

def ByOrder (P X : Position W D K) (f : Fin n → GateTrack m) (R : List (Row n m)) : Prop :=
  ∃ L, P.cut.Chronicle X.cut L R ∧ forestAt L = f

def Ordered (P X : Position W D K) : Prop :=
  ∃ f R, X.PriceTracked f ∧ P.ByOrder X f R ∧ Desc X.rowHeight R

theorem ByOrder.rows (h : P.ByOrder X f R) : R.toFinset = X.H := by
  obtain ⟨_,hist,_⟩ := h
  exact hist.rows

theorem ByOrder.nodup (h : P.ByOrder X f R) : R.Nodup := by
  obtain ⟨_,hist,_⟩ := h
  exact hist.nodup

theorem ByOrder.mem (h : P.ByOrder X f R) (a) (ha : a ∈ R) : a ∈ X.H :=
  Finset.subset_of_eq h.rows (List.mem_toFinset.mpr ha)

theorem ByOrder.refresh (h : P.ByOrder X f R) (act : Active X.L X.S X.G q A c) :
    P.ByOrder (X.refresh act) f R := by
  obtain ⟨L,hist,e⟩ := h
  exact ⟨L,.move hist (q := q) (A := A) (c := c) ⟨act.funds⟩,e⟩

theorem ByOrder.refresh_iff (act : Active X.L X.S X.G q A c) :
    P.ByOrder (X.refresh act) f R ↔ P.ByOrder X f R :=
  ⟨fun h => h.refresh X.now, fun h => h.refresh act⟩

theorem Ordered.start (bare : P.Bare) : P.Ordered P :=
  ⟨_,[],bare.tracked.prices,⟨fun _ => [],.start bare.cut,rfl⟩,List.Pairwise.nil⟩

theorem Ordered.push (h : P.Ordered X) (pos : X.Positive) (step : X.Step T Y r) :
    P.Ordered Y := by
  obtain ⟨f,R,track,⟨L,hist,rfl⟩,sorted⟩ := h
  refine ⟨_,_,track.step pos step,⟨_,.push hist pos step.cut,?_⟩,step.height_append sorted⟩
  exact hist.projection.append (T.sites X.A)

theorem Ordered.switch (h : P.Ordered X) (pos : X.Positive)
    (act : Active X.L X.S X.G X.p A c) : P.Ordered (X.refresh act) := by
  obtain ⟨f,R,track,hist,sorted⟩ := h
  exact ⟨f,R,track.switch pos act,hist.refresh act,sorted⟩

end TriangleFree.Search.Position

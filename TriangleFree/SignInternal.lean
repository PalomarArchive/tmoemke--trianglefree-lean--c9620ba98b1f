-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignRealize
public import TriangleFree.SignComponents

@[expose] public section

/-!
Prescribed component signs can be realized by ordinary edge orientations,
retaining any disjoint internal turns. The signs recorded on the original
edges and the reoriented signs need only agree on the component totals.
-/
namespace TriangleFree.Graph
open Signs Finset

variable {n m : ℕ} {C : Type*} [DecidableEq C] (G : Graph n m)
    (M N : DoubleWord n m) (π : DLink n m → C)

theorem linkAt_injective (b : Bool) (v : Fin n) : Function.Injective (linkAt (m := m) b v) := by
  intro i j
  refine Fin.addCases (fun p => ?_) (fun t => ?_) i <;>
    refine Fin.addCases (fun q => ?_) (fun u => ?_) j <;>
    simp only [linkAt,Fin.append_left,Fin.append_right] <;> simp

def componentNet (z : Signals n m) (c : C) (x : DSite n) : ℤ :=
  ∑ i with π (linkAt x.1 x.2 i) = c, z x.1 x.2 i

def localTurn (R : DSite n → DLink n m → DLink n m → Prop)
    (x : DSite n) (i j : Fin (m + 2)) : Prop :=
  R x (linkAt x.1 x.2 i) (linkAt x.1 x.2 j)

omit [DecidableEq C] in
theorem local_prescription {R : DSite n → DLink n m → DLink n m → Prop}
    (hR : ∀ x, Prescription (R x)) (x : DSite n) : Prescription (localTurn R x) :=
  ⟨fun h => (hR x).swap h,fun h eq => (hR x).free h (congrArg (linkAt x.1 x.2) eq),
    fun h k => linkAt_injective x.1 x.2 ((hR x).unique h k)⟩

def ChangeAt (x : DSite n) (i : Fin (m + 2)) : Prop :=
  G.slots M x.1 x.2 i ≠ G.slots N x.1 x.2 i

variable [Fintype C]
    {s : C → DSite n → ℤ}
    (R : DSite n → DLink n m → DLink n m → Prop)

theorem realize_nets
    (small : ∀ c, (univ.filter fun x => Odd (G.componentDegree M N π c x)).card ≤ 2)
    (hs : Labeling (G.componentDegree M N π) (G.bluePair N π) s)
    (hR : ∀ x, Prescription (R x))
    (same : ∀ x e f, R x e f → π e = π f) :
    ∃ z, G.incSign M N z ∧ componentNet π z = s ∧
      ∀ x : DSite n, ∀ i j, G.ChangeAt M N x i → G.ChangeAt M N x j →
        localTurn R x i j → z x.1 x.2 j = -z x.1 x.2 i := by
  obtain ⟨u,hu,group⟩ := realize π _ _ R (G.ld_row M N) (G.component_row M N π)
    (fun _ _ => rfl) small hs hR same
  refine ⟨_,G.incSign_of_labeling hu,?_,?_⟩
  · funext c x
    rcases x with ⟨b,v⟩
    have eq := group c (b,v)
    rw [sum_filter,sum_links _ b v (fun _ _ h => by
      split
      · exact hu.off _ _ (by simp [linkDegree,h])
      · rfl) (fun _ _ h => by
      split
      · exact hu.off _ _ (by simp [linkDegree,h])
      · rfl)] at eq
    rw [componentNet,sum_filter]
    exact eq
  · intro x i j hi hj p
    exact hu.force x _ _ ((G.ld_odd M N x.1 x.2 i).mpr hi)
      ((G.ld_odd M N x.1 x.2 j).mpr hj) p

end TriangleFree.Graph

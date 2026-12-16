-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignDegree

@[expose] public section

/-!
Applying simultaneous orientation with each doubled edge as its own
component gives balanced changes for all pairs of feasible words.
-/
namespace TriangleFree.Graph
open Signs

variable {n m : ℕ} (G : Graph n m) {M N : DoubleWord n m}

theorem incSign_of_labeling {R : DSite n → DLink n m → DLink n m → Prop}
    {s : DLink n m → DSite n → ℤ}
    (hs : Labeling (G.linkDegree M N) R s) :
    G.incSign M N (fun b v i => s (linkAt b v i) (b,v)) := by
  have opposite (e : DLink n m) : s e (G.ends e).1 = -s e (G.ends e).2 := by
    refine hs.opposite e (G.ends_ne e) ?_
    intro x h h'
    rw [G.ld_out M N e x h h']
    decide
  constructor
  · intro b v i ne
    exact hs.active _ _ ((G.ld_odd M N b v i).mpr ne)
  · intro b v i eq
    exact hs.off _ _ (fun h => (G.ld_odd M N b v i).mp h eq)
  · intro b i
    simpa only [linkAt,Fin.append_left,ends] using opposite (.inl (b,i))
  · intro v t
    simpa only [linkAt,Fin.append_right,ends] using opposite (.inr (v,t))
  · intro b v
    have eq := hs.col (b,v)
    rw [sum_links _ b v (fun _ _ h => hs.off _ _ (by simp [linkDegree,h]))
      (fun _ _ h => hs.off _ _ (by simp [linkDegree,h]))] at eq
    exact eq

theorem incSign_exists (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N) :
    ∃ z, G.incSign M N z := by
  obtain ⟨_,hs⟩ := matrix_signs (G.linkDegree M N) (fun _ _ _ => False)
    (G.ld_row M N) (fun x => by rw [G.ld_col M N hM hN x]; decide)
    (fun _ => ⟨fun h => h,fun h => False.elim h,fun h => False.elim h⟩)
  exact ⟨_,G.incSign_of_labeling hs⟩

end TriangleFree.Graph

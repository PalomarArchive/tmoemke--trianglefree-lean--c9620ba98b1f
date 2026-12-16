-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ComparePairs

@[expose] public section

namespace TriangleFree.Query.Probe
open Dual Finset
variable {V A X C : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
    [Fintype X] [DecidableEq X] {k d n m : ℕ}

structure Readers (W : Wires n m) (L : Law V A k) (d : ℕ) (C X : Type) where
  tree : C → Probe V A X
  depth : ∀ c, (tree c).Within d
  see : C → Finset (Port n m)
  signal : C → X → Port n m → ℚ
  reader : Port n m → C
  agree : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ p c, p ∈ see c →
    ∀ x y, (tree (reader p)).Reports x z → (tree c).Reports y z →
      signal (reader p) x p = signal c y p
  paired : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ p x y,
    (tree (reader p)).Reports x z → (tree (reader (W.rev p))).Reports y z →
      signal (reader (W.rev p)) y (W.rev p) = -signal (reader p) x p
  part : Fin n → Fin m → Fin m → X → ℚ
  split : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ v i x, (tree (reader (v,i))).Reports x z →
    signal (reader (v,i)) x (v,i) = ∑ j, part v i j x
  cancel : ∀ z, z.card ≤ 2*d → 0 < L.mass z → ∀ v i j x y,
    (tree (reader (v,i))).Reports x z → (tree (reader (v,j))).Reports y z →
      part v i j x = -part v j i y

variable {W : Wires n m} {L : Law V A k}

def Readers.observe (r : Readers W L d C X) (budget : 3*d < k) : Observations W C X := by
  refine observations W L r.tree r.depth budget.le r.see r.signal r.reader ?_ ?_ ?_
  · intro z hz pos p c seen x y hx hy
    obtain ⟨s,_,sz,ps,a,b⟩ := hx.small_pair hy (r.depth _) (r.depth _) hz pos
    exact r.agree s (by omega) ps p c seen x y a b
  · intro z hz pos p x y hx hy
    obtain ⟨s,_,sz,ps,a,b⟩ := hx.small_pair hy (r.depth _) (r.depth _) hz pos
    exact r.paired s (by omega) ps p x y a b
  intro v
  exact paired_balance L (fun i => r.tree (r.reader (v,i))) (fun _ => r.depth _) budget
    (fun i x => r.signal (r.reader (v,i)) x (v,i)) (r.part v)
    (fun z hz pos => r.split z hz pos v) (fun z hz pos => r.cancel z hz pos v)

theorem Readers.outcome (r : Readers W L d C X) (budget : 3*d < k) {c : C} {x : X}
    (pos : 0 < (r.observe budget).mass c x) :
    ∃ z, z.card ≤ d ∧ 0 < L.mass z ∧ (r.tree c).Reports x z := by
  obtain ⟨z,_,sz,p,h⟩ := (r.tree c).positive L ∅ (r.depth c) x pos
  exact ⟨z,by simpa using sz,p,h⟩

end TriangleFree.Query.Probe

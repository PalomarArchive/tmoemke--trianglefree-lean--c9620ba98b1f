-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Expanded
public import TriangleFree.Pivot

@[expose] public section

namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {A : Assignment n m}
    {L : Layout (Port n m)}

def directions (A : Assignment n m) (c : Port n m → Bool) : Port n m ⊕ Port n m → Bool :=
  Sum.elim (fun p => A p.1 p.2) c

def neutral (S : Domain n m) (G : Table n m ℝ) (x : Port n m → ℤ) := Changes S G x 0

theorem neutral_add (x y) (hx : neutral S G x) (hy : neutral S G y) : neutral S G (x+y) := by
  simpa only [neutral,add_zero] using Changes.add hx hy

theorem neutral_scale (k : ℤ) (x) (hx : neutral S G x) : neutral S G (k • x) := by
  simpa only [neutral,smul_zero] using Changes.scale k hx

theorem move_neutral (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (p q : Port n m) (e : Link S G A p q) :
    neutral S G (CycleOdd.sgn (A p.1 p.2) • unit p + CycleOdd.sgn (A q.1 q.2) • unit q) := by
  have top := sw_peak peak e
  have eq : eval (Sw A p q) G = eval A G := Finset.sum_congr rfl fun v _ =>
    le_antisymm ((peak v).2 _ (top v).1) ((top v).2 _ (peak v).1)
  have diff : change (Sw A p q) A =
      CycleOdd.sgn (A p.1 p.2) • unit p + CycleOdd.sgn (A q.1 q.2) • unit q := by
    funext r
    by_cases h : r = p
    · subst r
      rw [change,sw_first,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
      cases A p.1 p.2 <;> simp [CycleOdd.sgn,unit,e.ne]
    by_cases j : r = q
    · subst r
      rw [change,sw_second e,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
      cases A q.1 q.2 <;> simp [CycleOdd.sgn,unit,h]
    simp [change,sw_other e h j,unit,h,j]
  have var := Changes.pair (G := G) (Sw A p q) A (S := S)
    (fun v => (top v).1) (fun v => (peak v).1)
  rw [eq,sub_self,diff] at var
  exact var

theorem Layout.Regular.generic (reg : L.Regular S G)
    (peak : ∀ v, MaxWord (S v) (G v) (A v)) (c : Port n m → Bool) :
    Generic (L.turn (Link S G A) (directions A c))
      (fun z => CycleOdd.sgn (directions A c z)) L.mate :=
  L.generic_turn (real := neutral S G) reg neutral_add neutral_scale Changes.zero
    (move_neutral peak)

end TriangleFree.Search

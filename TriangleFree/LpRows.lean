-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Lp

@[expose] public section

namespace TriangleFree

namespace Graph
open Lp
variable {n m d r : ℕ} (G : Graph n m)

/-- The homogeneous rows of the lift and the tight elementary rows,
in that order. All slack elementary rows are padded by zero. -/
def coneRows (M : Word m) (L : Lift m d r) : Rows (m+d) (r+(m+n)) :=
  Fin.append (fun i => (Fin.append (L.edgeRow i) (L.auxRow i), 0))
    (fun j => (Fin.append (G.elementary M (Fin.append Sum.inl Sum.inr j)) (0 : Vec d), 0))

/-- The final two rows impose unit signed mass. -/
def normalRows (M : Word m) (L : Lift m d r) : Rows (m+d) (r+(m+n)+2) :=
  Fin.append (G.coneRows M L) (equality (Fin.append (sign M) (0 : Vec d)) 1)

/-- The objective is supported just on the projected coordinates. -/
def normalLP (M : Word m) (L : Lift m d r) (w : Vec m) :
    Lp (m+d) (r+(m+n)+2) :=
  ofRows (G.normalRows M L) (Fin.append w (0 : Vec d))

def zeroRow (d : ℕ) (Z : Finset (Fin m)) (i : Fin m) : Vec (m+d) :=
  Fin.append (if i ∈ Z then lower i else (0 : Vec m)) (0 : Vec d)

/-- Restrict to the reported optimal value, and impose the requested
coordinate zeros. The feasibility problem has a zero objective. -/
def faceLP (M : Word m) (L : Lift m d r) (w : Vec m) (v : ℚ) (Z : Finset (Fin m)) :
    Lp (m+d) (r+(m+n)+2+(2+2*m)) :=
  ofRows (Fin.append (G.normalRows M L)
    (Fin.append (equality (Fin.append w (0 : Vec d)) v) (zeros (zeroRow d Z)))) 0

theorem satisfies_coneRows (M : Word m) (L : Lift m d r) (y : Vec m) (z : Vec d) :
    Satisfies (G.coneRows M L) (Fin.append y z) ↔ L.Holds y z ∧ G.Local M y := by
  rw [coneRows,satisfies_append,← G.elementary_iff]
  simp only [Satisfies,dot_append,Query.dot_zero,add_zero,Lift.Holds]
  apply and_congr_right
  intro _
  refine (forall_append (fun i => dot (G.elementary M i) y ≤ 0) Sum.inl Sum.inr).trans ?_
  exact ⟨by rintro h (j|j)
            · exact h.1 j
            · exact h.2 j,
    fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩⟩

theorem normal_holds (M : Word m) (L : Lift m d r) (w y : Vec m) (z : Vec d) :
    (G.normalLP M L w).Holds (Fin.append y z) ↔
      (L.Holds y z ∧ G.Local M y) ∧ dot (sign M) y = 1 := by
  rw [normalLP,ofRows_holds,normalRows,satisfies_append,satisfies_coneRows,
    satisfies_equality,dot_append,Query.dot_zero,add_zero]

theorem normal_obj (M : Word m) (L : Lift m d r) (w y : Vec m) (z : Vec d) :
    dot (G.normalLP M L w).obj (Fin.append y z) = dot w y := by
  change dot (Fin.append w (0 : Vec d)) _ = _
  rw [dot_append,Query.dot_zero,add_zero]

theorem zeroRow_iff (Z : Finset (Fin m)) (y : Vec m) (z : Vec d) :
    (∀ i, dot (zeroRow d Z i) (Fin.append y z) = 0) ↔ ∀ i ∈ Z, y i = 0 := by
  simp only [zeroRow,dot_append,Query.dot_zero,add_zero]
  constructor
  · intro h i hi
    simpa [hi,dot_lower] using h i
  intro h i
  by_cases hi : i ∈ Z
  · simp [hi,dot_lower,h i hi]
  simp [hi]

theorem face_holds (M : Word m) (L : Lift m d r) (w : Vec m) (v : ℚ) (Z : Finset (Fin m))
    (y : Vec m) (z : Vec d) :
    (G.faceLP M L w v Z).Holds (Fin.append y z) ↔
      (G.normalLP M L w).Holds (Fin.append y z) ∧ dot w y = v ∧ ∀ i ∈ Z, y i = 0 := by
  rw [faceLP,ofRows_holds,satisfies_append,satisfies_append,satisfies_equality,
    dot_append,Query.dot_zero,add_zero,satisfies_zeros,zeroRow_iff]
  exact Iff.rfl

end Graph

end TriangleFree

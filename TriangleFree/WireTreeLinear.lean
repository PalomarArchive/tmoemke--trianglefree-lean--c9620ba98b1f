-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeForms

@[expose] public section

/-! Any change of the original word admits a fixed, signed contribution
at each book and each hub. The separate book amounts here are the
linear formulas, with no assertion of local optimality. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n) (a b : Fin n)

theorem oldSpokes_linear (e : Fin m) : WordLinear (fun X => P.oldSpokes T own X e) := by
  have side (u : Fin n) := WordLinear.masked (fun X => P.fan T X e u) (spokeId e u)
    (P.quoteAt T own e u) (P.fan_mask T e u)
  exact (side _).add (side _)

theorem routed_linear (l : P.Laws) (e : Fin m) :
    WordLinear (fun X => ((P.routed T X e).card : ℚ)) := by
  have lin := WordLinear.masked (fun X => P.routed T X e) (P.chordOf T) (fun _ => 1) (by
    intro X K
    rw [mem_routed,mem_routed,P.chords_mask l T X]
    tauto)
  simpa using lin

theorem charged_linear (l : P.Laws) (e : Fin m) :
    WordLinear (fun X => ∑ K ∈ P.charged T X (P.anchor T) e, P.pagePrice a b K) := by
  apply WordLinear.masked (fun X => P.charged T X (P.anchor T) e)
    (P.chordOf T) (P.pagePrice a b)
  intro X K
  rw [mem_charged,mem_charged,P.chords_mask l T X]
  tauto

theorem bookLinear_linear (l : P.Laws) (e : Fin m) :
    WordLinear (P.bookLinear T own a b e) :=
  ((P.oldSpokes_linear T own e).sub (WordLinear.scale (P.budget a b e / 2)
    ((P.routed_linear T l e).sub (WordLinear.bitAt e)))).add (P.charged_linear T a b l e)

theorem hubLinear_linear (i : Fin n) : WordLinear (P.hubLinear T own i) := by
  unfold hubLinear
  simp only [occupied_cast]
  exact WordLinear.scale _ (WordLinear.total _ (fun j X => G.incidence i j * bit (X j))
    fun j => WordLinear.scale _ (WordLinear.bitAt j))

theorem removedCoeff_value (l : P.Laws) (v : P.BookIndex T) (X : Word m) :
    value (P.removedCoeff T own a b v) X = P.pieceLinear T own a b v X := by
  rcases v with e|i
  · exact P.bookLinear_linear T own a b l e.val X
  exact P.hubLinear_linear T own i.val X

theorem removedCoeff_delta (l : P.Laws) (v : P.BookIndex T) (M N : Word m) :
    (∑ e, P.removedCoeff T own a b v e * (bit (N e) - bit (M e))) =
      P.pieceLinear T own a b v N - P.pieceLinear T own a b v M := by
  rw [← P.removedCoeff_value T own a b l v N,← P.removedCoeff_value T own a b l v M]
  exact dot_diff _ _ _

end TriangleFree.Forest.Model

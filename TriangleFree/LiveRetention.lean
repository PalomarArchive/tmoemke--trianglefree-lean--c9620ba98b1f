-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRoot
public import TriangleFree.LiveValue

@[expose] public section

/-!
While the reference stays maximizing, every neutral link remains
tight. If the real turns from reached inputs are neutral, the whole
input set persists, including all steps through centers.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {d : Port n m → ℝ} {t : ℝ}
    (act : Active X.L X.S X.G (X.along d t) X.A X.c)

theorem keep_neutral {p q : Port n m} (link : Link X.S X.current X.A p q)
    (neutral : rate (fun i => d (p.1,i)) (X.A p.1) p.2 +
      rate (fun i => d (q.1,i)) (X.A q.1) q.2 = 0) :
    Link X.S (X.refresh act).current X.A p q := by
  refine ⟨link.1,?_⟩
  rw [← link.1] at neutral
  have peak := act.peak p.1
  change Turn _ (shift X.G (X.along d t) p.1) _ _ _
  rw [X.along_current] at peak ⊢
  exact neutral_turn (X.now.peak p.1) link.2 neutral peak

theorem keep_inputs
    (follow : ∀ p q : Port n m, (X.net a bad).Input (.inl p) →
      Link X.S X.current X.A p q →
      rate (fun i => d (p.1,i)) (X.A p.1) p.2 +
        rate (fun i => d (q.1,i)) (X.A q.1) q.2 = 0) :
    ∀ z, (X.net a bad).Input z → ((X.refresh act).net a bad).Input z := by
  intro z h
  induction h with
  | start r => exact .start r
  | @step p q hp edge ok ih =>
    refine Network.Input.step (q := q) ih ?_ ok
    cases p <;> cases q
    · exact X.keep_neutral act edge (follow _ _ hp edge)
    · exact False.elim edge
    · exact False.elim edge
    · exact edge

end TriangleFree.Search.Position

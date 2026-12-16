-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkFree
public import TriangleFree.MarkAssignView
public import TriangleFree.MarkView
public import TriangleFree.MarkChainHeld

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

/-- Book turns needed for the visible charge argument. Each busy book
with a changing chord gets at least one such hook. A marked center is
reserved only for a charge at the marked partner. -/
structure BookTurns (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (J : Fin n → Fin m → Fin m → Prop) : Prop where
  opp : ∀ v i j, J v i j → Opposite M N i j
  leaf : ∀ {e}, e ∈ P.treeEdges T → ¬ P.Busy T M N pay e →
    ∀ K, P.Leaf T M N e K → ∃ v i j, J v i j ∧ i ∈ K.val ∧ j ∈ K.val
  hook : ∀ {e K}, P.Wants T M N pay e K →
    ∃ L, P.Wants T M N pay e L ∧ ∃ v, J v e (P.chordOf T L)
  center : ∀ {K w u v c e f}, Frame K w u v c e f → f ∈ P.treeEdges T →
    P.Needs T M N pay e K → 2 ≤ (P.fan T (tint M N) e w).card →
    Opposite M N e f → J w e f

/-- All turns at this step use one of three mechanisms. -/
def bookPair (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (F : Fin m → Fin n → Fin m → Fin m → Prop)
    (v : Fin n) (i j : Fin m) : Prop :=
  P.FreePair T M N pay F v i j ∨ P.ChordPair T M N pay v i j ∨ P.CenterPair T M N pay v i j

end TriangleFree.Forest.Model

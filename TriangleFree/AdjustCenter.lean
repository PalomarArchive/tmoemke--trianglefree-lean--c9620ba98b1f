-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustRoot

@[expose] public section

/-! A second page on an edge away from the central edge cannot have
the opposite central endpoint as its tip. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {a b u v x : Fin n} {e h g f i : Fin m}
    {K L : G.Page}

theorem Frame.tips_ne (H : Frame K a u v e h g) (J : Frame L x u v e f i) (ne : K ≠ L) :
    a ≠ x := by
  rintro rfl
  apply ne
  exact Subtype.ext (by rw [H.eq,J.eq,H.F.unique J.F,H.H.unique J.H])

variable {β : Type} [Fintype β] {P : Model G β}

theorem Frame.centered (H : Frame K a u v e h g) (l : P.Laws) (hk : K ∈ P.T)
    (strong : P.Strong e) (conn : Relation.EqvGen P.Adj a u) : P.Eligible g ∨ P.Eligible h := by
  by_contra! none
  exact l.leaf_outside H.E H.H.symm H.F.symm hk H.turn.mem H.swap.mem
    (P.strong_eligible strong) none.1 none.2 (.symm _ _ conn)

theorem Frame.no_opposite (H : Frame K a u v e h g) (J : Frame L x u v e f i) (l : P.Laws)
    (hl : L ∈ P.T) (strong : P.Strong e) (ab : P.Adj a b) (au : P.Adj a u)
    (bu : b ≠ u) (bv : b ≠ v) : b ≠ x := by
  rintro rfl
  obtain ⟨left,right⟩ := l.no_back ab.symm au ⟨e,H.E,P.strong_eligible strong⟩ bu H.F.ne bv
  rcases J.centered l hl strong (.trans _ _ _ (.rel _ _ ab.symm) (.rel _ _ au)) with gi|gf
  · exact left ⟨i,J.H,gi⟩
  · exact right ⟨f,J.F,gf⟩

end TriangleFree.Forest.Model

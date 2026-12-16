-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustCenter

@[expose] public section

/-! Assigning the central rebate to a changes exactly the prices of
pages and edges containing a and avoiding b. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {a b u v : Fin n} {e f g : Fin m}
    {K : G.Page} {β : Type} {P : Model G β}

def Touch (G : Graph n m) (K : G.Page) (a : Fin n) : Prop :=
  ∃ e ∈ K.val, G.incidence a e = 1

noncomputable def pagePrice [Fintype β] (P : Model G β) (a b : Fin n) (K : G.Page) : ℚ :=
  P.gain K + if Touch G K a ∧ ¬ Touch G K b then P.rebate a b else 0

noncomputable def budget [Fintype β] (P : Model G β) (a b : Fin n) (e : Fin m) : ℚ :=
  P.q e + if G.incidence a e = 1 ∧ G.incidence b e ≠ 1 then P.rebate a b else 0

theorem Frame.touch {x : Fin n} (H : Frame K x u v e f g) :
    Touch G K a ↔ a = x ∨ a = u ∨ a = v := by
  simp [Touch,H.eq,H.E.incidence,H.F.incidence,H.H.incidence]
  tauto

theorem Hit.avoids_deleted {x : Word m × β} {r : Vec n} (hit : P.Hit x e K)
    (h : G.incidence b e ≠ 1) (hx : P.Valid r x) (hb : r b = 2) : ¬Touch G K b := by
  rintro ⟨t,ht,atb⟩
  have ne : t ≠ e := fun eq => h (eq ▸ atb)
  have sel := hit.2.2 t ht
  rw [put_of_ne ne] at sel
  have nonneg := G.degree_nonneg_page (put x.1 t false) b
  rw [degree_put,atb,sel] at nonneg
  simp [bit] at nonneg
  linarith [P.deleted hx hb]

end TriangleFree.Forest.Model

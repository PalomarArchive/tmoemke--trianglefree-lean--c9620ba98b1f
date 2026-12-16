-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookStage
public import TriangleFree.BookForward

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

/-- Selected spokes in the book of e on the side at u, indexed by page. -/
noncomputable def fan (P : Model G β) (T : Finset (Fin n)) (X : Word m) (e : Fin m)
    (u : Fin n) : Finset G.Page :=
  P.T.filter fun K => ∃ w ∉ T, ∃ v f g, Frame K w u v e f g ∧ X g = true

omit [Fintype β] in
theorem mem_fan : K ∈ P.fan T X e u ↔ K ∈ P.T ∧
    ∃ w ∉ T, ∃ v f g, Frame K w u v e f g ∧ X g = true := by
  simp only [fan,mem_filter]

/-- Each selected chord is indexed by its centered page. -/
noncomputable def chords (P : Model G β) (T : Finset (Fin n)) (X : Word m) : Finset G.Page :=
  P.T.filter fun K => ∃ w u v e f g, Frame K w u v e f g ∧
    f ∈ P.treeEdges T ∧ g ∈ P.treeEdges T ∧ X e = true

theorem mem_chords : K ∈ P.chords T X ↔ K ∈ P.T ∧
    ∃ w u v e f g, Frame K w u v e f g ∧
      f ∈ P.treeEdges T ∧ g ∈ P.treeEdges T ∧ X e = true := by
  simp only [chords,mem_filter]

noncomputable def routed (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (e : Fin m) : Finset G.Page :=
  (P.chords T X).filter fun K => e ∈ K.val

theorem mem_routed : K ∈ P.routed T X e ↔ K ∈ P.chords T X ∧ e ∈ K.val := by
  simp only [routed,mem_filter]

def Thin (P : Model G β) (T : Finset (Fin n)) (X : Word m) (e : Fin m) : Prop :=
  ∀ i j, G.Links e i j → (P.fan T X e i).card ≤ 1

def Allocates (P : Model G β) (T : Finset (Fin n)) (X : Word m) (pay : G.Page → Fin m) : Prop :=
  ∀ K ∈ P.chords T X, pay K ∈ P.treeEdges T ∧ pay K ∈ K.val ∧
    X (pay K) = false ∧ P.Thin T X (pay K)

noncomputable def charged (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (pay : G.Page → Fin m) (e : Fin m) : Finset G.Page :=
  (P.chords T X).filter fun K => pay K = e

theorem mem_charged {pay : G.Page → Fin m} :
    K ∈ P.charged T X pay e ↔ K ∈ P.chords T X ∧ pay K = e := by
  simp only [charged,mem_filter]

end TriangleFree.Forest.Model

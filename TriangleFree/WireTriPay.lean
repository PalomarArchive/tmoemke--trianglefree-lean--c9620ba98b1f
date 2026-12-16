-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTriRead

@[expose] public section

namespace TriangleFree.Wiring
open Finset TriangleGate Forest.Model
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {K : G.Page}
variable {E : Type} [DecidableEq E] {M N : Word m} {A B : Word 6}
    {t : Fin m → E} {s : Fin 6 → E} {f g : E → Fin 6} {I : Finset E}

def TurnProtects (K : G.Page) (M N : Word m) (t : Fin m → E) : Prop :=
  (∀ e ∈ K.val, M e = true ∨ N e = true) →
    ∃ e ∈ K.val, ∃ d ∈ K.val,
      M e = false ∧ N e = true ∧ M d = true ∧ N d = false ∧ t e = t d

omit [DecidableEq E] in
theorem TurnProtects.local_pair (keep : TurnProtects K M N t) (q : TriOrder K) :
    Protected (M ∘ q.e) (N ∘ q.e) (t ∘ q.e) := by
  by_cases visible : ∀ e ∈ K.val, M e = true ∨ N e = true
  · obtain ⟨e,he,d,hd,off,_,_,missing,same⟩ := keep visible
    obtain ⟨i,rfl⟩ := q.edge_surj he
    obtain ⟨j,rfl⟩ := q.edge_surj hd
    exact ⟨i,j,off,missing,same⟩
  push Not at visible
  obtain ⟨e,he,old,new⟩ := visible
  obtain ⟨i,rfl⟩ := q.edge_surj he
  exact ⟨i,i,Bool.eq_false_iff.mpr old,Bool.eq_false_iff.mpr new,rfl⟩

/-- On a retained page it suffices to check a single protected turn if
visible, the load changes on individual trails, and their exposed ends.
The credit is the original weighted edge change on the page. -/
theorem page_trails (G : Graph n m) (w : Vec m) (K : G.Page)
    (ref : ∀ i, (∑ j, if (pageTile G w K).loc j = i then bit (A j) else 0) =
      ∑ e ∈ K.val, G.incidence i e * bit (M e))
    (keep : TurnProtects K M N t) (cover : ∀ i ∈ K.val, M i ≠ N i → t i ∈ I)
    (each : ∀ h ∈ I, ∀ i, (∑ j, if (pageTile G w K).loc j = i then
      bit (blend A B s {h} j) else 0) =
      ∑ e ∈ K.val, G.incidence i e * bit (blend M N t {h} e))
    (ends : ∀ h ∈ I, ∀ i, (s i = h ∧ A i ≠ B i) ↔ (i = f h ∨ i = g h) ∧ f h ≠ g h) :
    Trails.Pays f g I (pageTile G w K).cell.S A (pageTile G w K).cell.F
      (∑ e ∈ K.val, w e * (bit (N e) - bit (M e))) := by
  let q := triOrder K
  have r : loads vertex A = deg (M ∘ q.e) := (q.loads_iff A M).mp ref
  have a (h) (hh : h ∈ I) : loads vertex (blend A B s {h}) =
      deg (blend (M ∘ q.e) (N ∘ q.e) (t ∘ q.e) {h}) :=
    (q.loads_iff _ (blend M N t {h})).mp (each h hh)
  have pay := triangle_trails (w ∘ q.e) r (keep.local_pair q)
    (fun i => cover _ (q.edge_mem i)) a ends
  rw [q.local_value,q.local_value] at pay
  simp only [mul_sub,sum_sub_distrib]
  exact pay

end TriangleFree.Wiring

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookDelete

@[expose] public section

/-! The contribution of the deleted edges splits off exactly for
both weights and degrees. Conversely a word of the smaller graph
extends to an original word blank on the deleted set. -/
namespace TriangleFree.Graph
open Finset
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k} {F : Finset (Fin m)}
    {edge : Fin k → Fin m} {page : H.Page → G.Page}

theorem Cut.split_sum {α : Type} [AddCommMonoid α] (C : G.Cut F H edge page) (f : Fin m → α) :
    (∑ e, f e) = (∑ i, f (edge i)) + ∑ e ∈ F, f e := by
  rw [← sum_sdiff (subset_univ F)]
  congr 1
  symm
  refine sum_bij (fun i _ => edge i) (fun i _ => mem_sdiff.mpr ⟨mem_univ _,C.outside i⟩)
    (fun _ _ _ _ eq => C.inj eq) ?_ (fun _ _ => rfl)
  intro e he
  obtain ⟨i,hi⟩ := C.onto e (mem_sdiff.mp he).2
  exact ⟨i,mem_univ _,hi⟩

theorem Cut.value (C : G.Cut F H edge page) (X : Word m) (w : Vec m) :
    TriangleFree.value w X = TriangleFree.value (w ∘ edge) (X ∘ edge) +
      ∑ e ∈ F, w e * bit (X e) :=
  C.split_sum (fun e => w e * bit (X e))

theorem Cut.degree (C : G.Cut F H edge page) (X : Word m) (i : Fin n) :
    G.degree X i = H.degree (X ∘ edge) i + ∑ e ∈ F, G.incidence i e * bit (X e) := by
  have same : G.incidence i ∘ edge = H.incidence i := by
    funext j
    simp only [Function.comp_apply,incidence,C.same]
  rw [Graph.degree,C.value,same]
  rfl

theorem Cut.extend (C : G.Cut F H edge page) (Y : Word k) :
    ∃ X : Word m, X ∘ edge = Y ∧ TriangleFree.Forest.Blank F X := by
  refine ⟨Function.extend edge Y (fun _ => false),funext (C.inj.extend_apply Y _),?_⟩
  intro e he
  exact Function.extend_apply' Y _ e (fun ⟨i,hi⟩ => C.outside i (hi.symm ▸ he))

end TriangleFree.Graph

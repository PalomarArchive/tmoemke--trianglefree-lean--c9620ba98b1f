-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireSeparate

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m : ℕ}

open TriangleGate
variable {G : Graph n m} {K : G.Page}

namespace TriOrder
variable (q : TriOrder K)

theorem vertex_injective : Function.Injective q.u := by
  have a := q.frame.H.ne
  have b := q.frame.F.ne
  have c := q.frame.E.ne
  intro i j h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    first | rfl | exact False.elim (a h) | exact False.elim (b h) | exact False.elim (c h)
          | exact False.elim (a h.symm) | exact False.elim (b h.symm) | exact False.elim (c h.symm)

theorem incidence_payment (x : Counts) (c : Fin 3) :
    payment (G.incidence (q.u c) ∘ q.e) x = x c := by
  simp [payment,q.local_prices,q.vertex_injective.eq_iff]

theorem local_degree (X : Word m) (c : Fin 3) :
    (∑ e ∈ K.val, G.incidence (q.u c) e * bit (X e)) = (deg (X ∘ q.e) c : ℚ) := by
  rw [← q.local_value,← payment_degree,q.incidence_payment]

theorem loads_iff (A : Word 6) (X : Word m) :
    (∀ i, (∑ j, if q.u (vertex j) = i then bit (A j) else 0) =
      ∑ e ∈ K.val, G.incidence i e * bit (X e)) ↔ loads vertex A = deg (X ∘ q.e) := by
  refine ⟨?_,q.physical_load A X⟩
  intro h
  funext c
  apply Int.cast_injective (α := ℚ)
  rw [← q.incidence_payment, payment_loads,← q.local_degree]
  simpa only [value,q.local_prices,ite_mul,one_mul,zero_mul] using h (q.u c)

include q in
theorem unique_word {X Y : Word m} (h : ∀ i,
    (∑ e ∈ K.val, G.incidence i e * bit (X e)) =
      ∑ e ∈ K.val, G.incidence i e * bit (Y e)) :
    ∀ e ∈ K.val, X e = Y e := by
  have same : X ∘ q.e = Y ∘ q.e := by
    apply deg_injective
    funext c
    apply Int.cast_injective (α := ℚ)
    rw [← q.local_degree,← q.local_degree,h]
  rw [q.frame.eq]
  simp only [forall_mem_insert,mem_singleton,forall_eq]
  exact ⟨congrFun same 0,congrFun same 1,congrFun same 2⟩

end TriOrder

theorem bit_injective : Function.Injective bit := by
  intro x y he
  cases x <;> cases y <;> simp [bit] at he ⊢

theorem single_load (e : Fin m) (A : Word 2) (X : Word m)
    (h : ∀ i, (∑ j, if edgeEnd G e j = i then bit (A j) else 0) =
      ∑ d ∈ ({e} : Finset (Fin m)), G.incidence i d * bit (X d)) :
    A 0 = X e ∧ A 1 = X e := by
  have a := h (G.edge e).1
  have b := h (G.edge e).2
  have ne := (G.ordered e).ne
  simp [Fin.sum_univ_two,edgeEnd,Graph.incidence,ne,ne.symm] at a b
  exact ⟨bit_injective a,bit_injective b⟩

end TriangleFree.Wiring

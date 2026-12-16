-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTriBlend

@[expose] public section

/-! A missing edge or a coupled pair keeps each hybrid proper. Equality
of vertex loads only has to be checked one trail at a time. This covers
closed trails by allowing equal initial and final ports. -/
namespace TriangleFree.Wiring
open Finset TriangleGate
variable {E : Type} [DecidableEq E] {M N : Word 3} {A B : Word 6}
    {t : Fin 3 → E} {s : Fin 6 → E} {f g : E → Fin 6} {I : Finset E}

def Protected (M N : Word 3) (t : Fin 3 → E) : Prop :=
  ∃ e e', M e = false ∧ N e' = false ∧ t e = t e'

theorem Protected.proper (h : Protected M N t) (J : Finset E) :
    Proper (blend M N t J) := by
  obtain ⟨e,e',off,missing,same⟩ := h
  have some : ∃ i, blend M N t J i = false := by
    by_cases active : t e ∈ J
    · exact ⟨e',by simp [blend,← same,active,missing]⟩
    exact ⟨e,by simp [blend,off,active]⟩
  obtain ⟨i,hi⟩ := some
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr hi)

theorem blend_degree (M N : Word 3) (t : Fin 3 → E) (J : Finset E) (v : Fin 3) :
    deg (blend M N t J) v - deg M v =
      ∑ j ∈ J, (deg (blend M N t {j}) v - deg M v) := by
  have two (x y : Fin 3) :
      ((blend M N t J x).toNat + ((blend M N t J y).toNat : ℤ)) -
      ((M x).toNat + ((M y).toNat : ℤ)) =
        ∑ j ∈ J, (((blend M N t {j} x).toNat + ((blend M N t {j} y).toNat : ℤ)) -
                  ((M x).toNat + ((M y).toNat : ℤ))) := by
    simp only [add_sub_add_comm,sum_add_distrib]
    exact congrArg₂ (· + ·) (blend_stat M N t J x (fun b => (b.toNat : ℤ)))
      (blend_stat M N t J y (fun b => (b.toNat : ℤ)))
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl|rfl|rfl
  · exact two 1 2
  · exact two 0 2
  · exact two 0 1

theorem blend_matches (ref : loads vertex A = deg M)
    (each : ∀ j ∈ I, loads vertex (blend A B s {j}) = deg (blend M N t {j}))
    {J : Finset E} (sub : J ⊆ I) :
    loads vertex (blend A B s J) = deg (blend M N t J) := by
  funext v
  suffices loads vertex (blend A B s J) v - loads vertex A v =
      deg (blend M N t J) v - loads vertex A v by omega
  rw [blend_loads,ref,blend_degree]
  exact sum_congr rfl fun j hj => by rw [each j (sub hj)]

theorem triangle_trails (w : Vec 3) (ref : loads vertex A = deg M)
    (keep : Protected M N t) (cover : ∀ i, M i ≠ N i → t i ∈ I)
    (each : ∀ j ∈ I, loads vertex (blend A B s {j}) = deg (blend M N t {j}))
    (ends : ∀ j ∈ I, ∀ i, (s i = j ∧ A i ≠ B i) ↔ (i = f j ∨ i = g j) ∧ f j ≠ g j) :
    Trails.Pays f g I domain A (value (fun i => prices w (vertex i))) (value w N - value w M) := by
  apply Trails.pays_of_additive (fun j => value w (blend M N t {j}) - value w M)
  · rw [← blend_value]
    have full : blend M N t I = N := by
      funext i
      by_cases eq : M i = N i
      · simp [blend,eq]
      simp [blend,cover i eq]
    rw [full]
  intro _ _ J sub _
  have ok := valid_degree (keep.proper J)
  have matched := blend_matches ref each sub
  refine ⟨blend A B s J,(mem_domain _).mpr ⟨fun _ _ => trivial,matched.symm ▸ ok⟩,
    blend_realizes A B s J (fun j hj => blend_ends A B s (ends j (sub hj))),?_⟩
  rw [value_equation vertex w matched,value_equation vertex w ref,blend_value]

end TriangleFree.Wiring

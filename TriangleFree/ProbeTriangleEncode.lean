-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeTriangleGate

@[expose] public section

/-! Canonical occupation of the first required slots gives a section of
the six-bit gate. The degree triple determines the physical edges. -/
namespace TriangleFree.TriangleGate

def encode (x : Counts) : Word 6 := fun i =>
  decide ((i.val % 2 : ℕ) < x (vertex i))

theorem loads_encode {x : Counts} (h : valid x) : loads vertex (encode x) = x := by
  rcases list_valid h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply triple_ext <;> decide

theorem triangle_encode {Z : Word 3} (h : Proper Z) :
    encode (deg Z) ∈ domain ∧ loads vertex (encode (deg Z)) = deg Z ∧
      ∀ w, value (fun i => prices w (vertex i)) (encode (deg Z)) = value w Z := by
  have eq := loads_encode (valid_degree h)
  refine ⟨(mem_domain _).mpr ⟨fun _ _ => trivial,?_⟩,eq,fun w => value_equation vertex w eq⟩
  rw [eq]
  exact valid_degree h

theorem deg_injective : Function.Injective deg := by
  intro X Y eq
  have h0 := congrFun eq 0
  have h1 := congrFun eq 1
  have h2 := congrFun eq 2
  norm_num [deg,triple] at h0 h1 h2
  funext i
  have ne : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have bit_eq (u v : Bool) (h : u.toNat = v.toNat) : u = v := by
    cases u <;> cases v <;> simp_all
  apply bit_eq
  rcases ne with rfl | rfl | rfl <;> omega

end TriangleFree.TriangleGate

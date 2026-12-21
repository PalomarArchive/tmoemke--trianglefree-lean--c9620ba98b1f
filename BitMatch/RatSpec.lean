-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.Feasibility
public import TriangleFree.LpCorrect

@[expose] public section

/-! The row interface of the graph proof, including zero-dimensional systems. -/
namespace BitMatch
open TriangleFree TriangleFree.Lp RationalLP
variable {n m p r s : ℕ}

def packRows (R : Rows p r) : QRows :=
  List.ofFn fun i => (List.ofFn (R i).1, (R i).2)

theorem pack_spec (R : Rows p r) :
    qfeas (p,packRows R) = true ↔ ∃ Y, Satisfies R Y :=
  qfeas_spec (fun i => (R i).1) (fun i => (R i).2)

theorem ofFn_append {α : Type} (a : Fin r → α) (b : Fin s → α) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  simp [List.ofFn_add]

theorem pack_append (A : Rows p r) (B : Rows p s) :
    packRows (Fin.append A B) = packRows A ++ packRows B := by
  simp [packRows,List.ofFn_add]

theorem pack_one (a : Vec p) (b : ℚ) :
    packRows (fun _ : Fin 1 => (a,b)) = [(List.ofFn a,b)] := by
  simp [packRows,List.ofFn_succ]

theorem pack_zeros (a : Fin r → Vec p) :
    packRows (zeros a) =
      (List.ofFn fun i => (List.ofFn (a i), (0:ℚ))) ++
      (List.ofFn fun i => (List.ofFn (-a i), (0:ℚ))) := by
  have hc {u v : ℕ} (e : u = v) (R : Rows p v) :
      packRows (R ∘ Fin.cast e) = packRows R := by subst u; rfl
  rw [zeros,hc,pack_append]; rfl

end BitMatch

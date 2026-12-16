-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarWires

@[expose] public section

/-! Charge each edge at the smaller endpoint of copy one. Every
feasible gate assignment projects to an ordinary simple 2-matching. -/
namespace TriangleFree.Graph.Ordinary
open TriangleFree.Dual DoubleWord Finset

variable {n m : ℕ} (G : Graph n m)

noncomputable def owner (i : Fin m) := site n (false, (G.edge i).1)

noncomputable def read (B : Assignment (gates n) (m+2)) : Word m :=
  fun i => B (owner G i) (Fin.castAdd 2 i)

noncomputable def prices (w : Vec m) (p : Fin (gates n)) : Vec (m+2) :=
  Fin.append (fun i => if owner G i = p then w i else 0) 0

noncomputable def scores (w : Vec m) : Table (gates n) (m+2) ℚ :=
  fun p => value (prices G w p)

theorem exchange (w : Vec m) (p : Fin (gates n)) :
    Exchange (domain G p) (scores G w p) :=
  two_exchange (mem_domain G p) _

theorem score_eq (w : Vec m) (p : Fin (gates n)) (X : Word (m+2)) :
    scores G w p X = ∑ i, if owner G i = p then w i * bit (X (Fin.castAdd 2 i)) else 0 := by
  unfold scores value
  rw [Fin.sum_univ_add]
  simp [prices,ite_mul]

theorem eval_eq (w : Vec m) (B : Assignment (gates n) (m+2)) :
    eval B (scores G w) = value w (read G B) := by
  simp only [eval,score_eq]
  rw [sum_comm]
  simp [value,read]

theorem read_assign (B : DoubleWord n m) : read G (assign G B) = first B := by
  funext i
  simp only [read,owner,assign,Equiv.symm_apply_apply,G.slots_left]
  rfl

theorem read_at {B : Assignment (gates n) (m+2)} (h : Agrees (wires G) B)
    (i : Fin m) (v : Fin n) (hv : (G.edge i).1 = v ∨ (G.edge i).2 = v) :
    read G B i = B (site n (false,v)) (Fin.castAdd 2 i) := by
  rcases hv with rfl | rfl
  · rfl
  · simpa only [read,wires,owner,Equiv.symm_apply_apply,other,Fin.append_left,Equiv.swap_apply_left]
      using h (owner G i, Fin.castAdd 2 i)

theorem read_degree {B : Assignment (gates n) (m+2)} (h : Dual.Feasible (wires G) (domain G) B)
    (v : Fin n) : G.degree (read G B) v ≤ 2 := by
  let p := site n (false,v)
  have two := ((mem_domain G _ _).mp (h.1 p)).2
  rw [Fin.sum_univ_add] at two
  unfold degree value
  rw [← two]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (sum_nonneg fun t _ => ?_)
  · unfold incidence
    split
    next hv => rw [read_at G h.2 i v hv,one_mul]
    next => simp only [zero_mul]; unfold bit; split <;> norm_num
  · unfold bit
    split <;> norm_num

def Unrestricted (M : Word m) (w : Vec m) : Prop :=
  ∀ X, (∀ v, G.degree X v ≤ 2) → value w X ≤ value w M

theorem optimal {M : Word m} {w : Vec m} (opt : Unrestricted G M w)
    (B : Assignment (gates n) (m+2)) (h : Dual.Feasible (wires G) (domain G) B) :
    eval B (scores G w) ≤ eval (assign G (G.double M)) (scores G w) := by
  rw [eval_eq,eval_eq,read_assign,G.first_double]
  exact opt _ (read_degree G h)

end TriangleFree.Graph.Ordinary

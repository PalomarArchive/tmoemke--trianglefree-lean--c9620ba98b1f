-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubParity
public import TriangleFree.HubDegree
public import TriangleFree.ArgumentPairs

@[expose] public section

/-! Count each route once at every edge it traverses. The traffic parity
at each vertex is determined by the arguments there. On a forest this
determines each individual edge parity. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ}

def traffic {ι : Type} (C : Finset (ι × ι)) (path : ι × ι → Finset (Fin m)) (e : Fin m) : ℕ :=
  (C.filter (fun q => e ∈ path q)).card

theorem traffic_sum {ι α : Type} [Semiring α] (C : Finset (ι × ι))
    (path : ι × ι → Finset (Fin m)) (E : Finset (Fin m)) (sub : ∀ q ∈ C, path q ⊆ E)
    (f : Fin m → α) :
    (∑ e ∈ E, f e * (traffic C path e : α)) = ∑ q ∈ C, ∑ e ∈ path q, f e := by
  simp only [traffic,← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun q hq => by rw [sum_ite_mem,inter_eq_right.mpr (sub q hq)]

variable {G : Graph n m} {β : Type} [Fintype β] {P : Model G β} {T : Finset (Fin n)}

theorem flow_parity (l : P.Laws) {ι : Type} [DecidableEq ι] {A : Finset ι}
    {C : Finset (ι × ι)} (pairs : Pairing A C) (h : ι → Fin n) (p : Fin m → Bool)
    (path : ι × ι → Finset (Fin m))
    (routes : ∀ q ∈ C, ∃ V ⊆ T, ∃ W B L, P.Route (h q.1) (h q.2) V W B L ∧ path q = P.treeEdges V)
    (cong : ∀ v, Even ((∑ i ∈ A, if h i = v then 1 else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (p e).toNat)) :
    ∀ e ∈ P.treeEdges T, Even (traffic C path e + (p e).toNat) := by
  have sub (q) (hq : q ∈ C) : path q ⊆ P.treeEdges T := by
    obtain ⟨V,sv,_,_,_,_,eq⟩ := routes q hq
    rw [eq]
    intro e he
    obtain ⟨ge,i,j⟩ := mem_treeEdges.mp he
    exact mem_treeEdges.mpr ⟨ge,sv i,sv j⟩
  apply l.edge_parity (fun e => traffic C path e + (p e).toNat)
  intro v
  let atV : ι → ℕ := fun i => if h i = v then 1 else 0
  have parity : Even ((∑ q ∈ C, ∑ e ∈ path q, countAt G v e) + ∑ i ∈ A, atV i) := by
    rw [← pairs.total atV,← sum_add_distrib]
    apply even_sum
    intro q hq
    obtain ⟨V,_,_,_,_,r,eq⟩ := routes q hq
    rw [eq,← add_assoc]
    exact r.count_at l v
  have result : Even (∑ e ∈ P.treeEdges T, countAt G v e * (traffic C path e + (p e).toNat)) := by
    simp only [mul_add,sum_add_distrib,Nat.even_add]
    have eq := traffic_sum C path _ sub (countAt G v)
    simp only [Nat.cast_id] at eq
    rw [eq]
    exact (Nat.even_add.mp parity).trans (Nat.even_add.mp (cong v))
  simpa only [countAt,ite_mul,one_mul,zero_mul] using result

end TriangleFree.Forest.Model

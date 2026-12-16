-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainTrackBase

@[expose] public section

namespace TriangleFree.Wiring
open LocalTurn Finset TriangleGate
variable {n m r d : ℕ} {G : Graph n m} {K : G.Page}

/-- Test the initial placement equation in the rational coordinates
used by the signal and payment calculations. -/
theorem Track.labels_of_bits {D : Track d m r} {W : Fin d → Word 2}
    (eq : ∀ v, (∑ b, bit (W v b)) = ∑ i ∈ D.edges, bit (D.X v (D.index i))) :
    D.Labels W := by
  intro v
  have pick : picked (D.X v) ∩ D.group = D.group.filter (fun i => D.X v i = true) := by
    ext; simp [and_comm]
  have bits (a : Bool) : (a.toNat : ℚ) = bit a := by cases a <;> simp [bit]
  rw [pick,card_filter]
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_sum,Nat.cast_sum,group,sum_image D.inj.injOn]
  simp only [bits,eq]
  exact sum_congr rfl fun i _ => by cases D.X v (D.index i) <;> simp [bit]

theorem TriOrder.physical_of_split (q : TriOrder K) (A : Word 6) (X : Word m)
    (same : ∀ v, (∑ b, bit (pageSplit A v b)) =
      ∑ e ∈ K.val, G.incidence (q.u v) e * bit (X e)) (i : Fin n) :
    (∑ j, if q.u (vertex j) = i then bit (A j) else 0) =
      ∑ e ∈ K.val, G.incidence i e * bit (X e) := by
  apply q.physical_load
  funext v
  apply Int.cast_injective (α := ℚ)
  rw [← q.incidence_payment,payment_loads,← q.local_degree,← same v,← pageSplit_sum q A v]
  simp only [value,q.local_prices,ite_mul,one_mul,zero_mul]

theorem Track.PageData.labels {D : Track 3 m r} {M N : Word m} {W : Word 6}
    (data : D.PageData K M N)
    (ref : ∀ i, (∑ j, if (triOrder K).u (vertex j) = i then bit (W j) else 0) =
      ∑ e ∈ K.val, G.incidence i e * bit (M e)) :
    D.Labels (pageSplit W) := by
  apply Track.labels_of_bits
  intro v
  rw [← pageSplit_sum (triOrder K),ref,data.edges]
  refine sum_congr rfl fun i hi => ?_
  rw [data.left v i hi,Graph.incidence]
  split <;> simp [bit]

end TriangleFree.Wiring

namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {x : Transcript n A.edges}

theorem retained_labels (_p : BookPath A B r rep) (P : ↥B.model.T)
    {Y : (separated B.graph B.model.T B.model.w).State}
    {D : Track 3 B.edges (A.edges + 2)}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (data : D.PageData P.val (M ∘ rep.edge) (reported x ∘ rep.edge)) :
    D.Labels (pageSplit (Y (.inl P))) :=
  data.labels (ref.load (.inl P))

end TriangleFree.Forest.Stage.BookPath

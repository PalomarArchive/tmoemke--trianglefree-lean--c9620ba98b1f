-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardParity
public import TriangleFree.ForwardLocal

@[expose] public section

/-! Local book parities imply a single parity equation at each original
vertex. Each book contributes the spokes of the incident arm, plus its
own central bit. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d : Fin m}

def arm (G : Graph n m) (i : Fin n) (e : Fin m) (U V : Finset G.Page) : ℕ :=
  (if (G.edge e).1 = i then U.card else 0) + (if (G.edge e).2 = i then V.card else 0)

theorem arm_count (G : Graph n m) (i : Fin n) (e : Fin m) (U V : Finset G.Page) :
    arm G i e U V = countAt G i e * (if (G.edge e).1 = i then U.card else V.card) := by
  by_cases left : (G.edge e).1 = i
  · have right : (G.edge e).2 ≠ i := fun h => (G.ordered e).ne (left.trans h.symm)
    simp [arm,countAt,left,right]
  by_cases right : (G.edge e).2 = i <;> simp [arm,countAt,left,right]

theorem HubPlan.forward_balance (R : P.HubPlan S T a b d own) (l : P.Laws)
    (X : Word m) (i : Fin n) (p : Fin m → Bool) (U V : Fin m → Finset G.Page)
    (valid : ∀ e ∈ P.treeEdges T, ValidBook (X e) (P.routed T X e).card
      (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2) (p e) (U e) (V e)) :
    Even ((∑ e ∈ P.treeEdges T, (countAt G i e * (p e).toNat + arm G i e (U e) (V e))) +
      ((∑ e ∈ P.treeEdges T, (countAt G i e * (X e).toNat +
        arm G i e (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2))) +
        ∑ K ∈ P.chords T X, countAt G i (P.chordOf T K))) := by
  let s := fun e => if (G.edge e).1 = i then (U e).card else (V e).card
  let t := fun e => if (G.edge e).1 = i then (P.fan T X e (G.edge e).1).card
    else (P.fan T X e (G.edge e).2).card
  have parity (e) (he : e ∈ P.treeEdges T) : Even ((p e).toNat + s e + t e +
      (X e).toNat + (P.routed T X e).card) := by
    by_cases left : (G.edge e).1 = i
    · have h := (valid e he).parity_left
      simp only [s,t,left,↓reduceIte,Nat.even_iff] at h ⊢
      omega
    · have h := (valid e he).parity_right
      simp only [s,t,left,↓reduceIte,Nat.even_iff] at h ⊢
      omega
  rw [← add_assoc,← sum_add_distrib]
  have eq (e : Fin m) (_he : e ∈ P.treeEdges T) :
      countAt G i e * (p e).toNat + arm G i e (U e) (V e) +
        (countAt G i e * (X e).toNat +
          arm G i e (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2)) =
        countAt G i e * ((p e).toNat + s e + t e + (X e).toNat) := by
    simp only [arm_count,mul_add,s,t]
    ac_rfl
  rw [sum_congr rfl eq]
  exact R.forward_parity l X i p s t parity

end TriangleFree.Forest.Model

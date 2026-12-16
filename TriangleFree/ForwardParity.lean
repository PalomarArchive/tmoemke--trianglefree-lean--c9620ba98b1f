-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardSum
public import TriangleFree.ForwardData

@[expose] public section

/-! Replacing a chord by its two partners changes the number of incidences
by two at its center and by zero elsewhere. The same parity survives
the independent repairs in every book, including several at one hub. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {K : G.Page}

theorem ChordAt.count_even (ch : P.ChordAt T K e) (l : P.Laws) (i : Fin n) :
    Even ((∑ f ∈ P.treeEdges T ∩ K.val, countAt G i f) + countAt G i e) := by
  have out := ch.not_tree l
  obtain ⟨w,u,v,f,g,H,hf,hg⟩ := ch
  have sub : ({f,g} : Finset _) ⊆ P.treeEdges T :=
    insert_subset_iff.mpr ⟨hf,singleton_subset_iff.mpr hg⟩
  rw [H.eq,inter_insert_of_notMem out,inter_eq_right.mpr sub,
    sum_pair (H.F.apart H.H H.E.ne.symm),countAt_link H.F,countAt_link H.H,countAt_link H.E]
  exact ⟨(if w = i then 1 else 0) + (if u = i then 1 else 0) +
    (if v = i then 1 else 0),by ac_rfl⟩

theorem HubPlan.routed_parity (_R : P.HubPlan S T a b d own) (l : P.Laws)
    (X : Word m) (i : Fin n) :
    Even ((∑ e ∈ P.treeEdges T, countAt G i e * (P.routed T X e).card) +
      ∑ K ∈ P.chords T X, countAt G i (P.chordOf T K)) := by
  have eq := P.routed_sum T X (countAt G i)
  simp only [Nat.cast_id] at eq
  rw [eq,← sum_add_distrib]
  apply even_sum
  intro K hk
  exact (P.chordOf_spec l hk).1.count_even l i

theorem HubPlan.forward_parity (R : P.HubPlan S T a b d own) (l : P.Laws)
    (X : Word m) (i : Fin n) (p : Fin m → Bool) (s t : Fin m → ℕ)
    (parity : ∀ e ∈ P.treeEdges T, Even ((p e).toNat + s e + t e +
      (X e).toNat + (P.routed T X e).card)) :
    Even ((∑ e ∈ P.treeEdges T, countAt G i e * ((p e).toNat + s e + t e + (X e).toNat)) +
      ∑ K ∈ P.chords T X, countAt G i (P.chordOf T K)) := by
  apply Nat.even_add.mpr
  refine Iff.trans ?_ (Nat.even_add.mp (R.routed_parity l X i))
  rw [← Nat.even_add,← sum_add_distrib]
  apply even_sum
  intro e he
  rw [← mul_add]
  exact (parity e he).mul_left _

end TriangleFree.Forest.Model

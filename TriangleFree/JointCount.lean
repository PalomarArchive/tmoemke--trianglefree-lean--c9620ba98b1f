-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointSize

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

/-- Multiplicity including artificial center occurrences of routed chords. -/
noncomputable def jointCount (P : Model H β) (T : Finset (Fin n)) (i : Fin n)
    (e j : Fin m) : ℕ :=
  countAt H i e * ((P.fan T (Graph.single j) e i).card + (Graph.single j e).toNat +
    (P.routed T (Graph.single j) e).card)

theorem joint_arm (P : Model H β) (T : Finset (Fin n)) (i : Fin n) (e j : Fin m) :
    P.jointCount T i e j = (countAt H i e * (Graph.single j e).toNat +
      arm H i e (P.fan T (Graph.single j) e (H.edge e).1)
        (P.fan T (Graph.single j) e (H.edge e).2)) +
      countAt H i e * (P.routed T (Graph.single j) e).card := by
  rw [jointCount,mul_add,mul_add,add_comm (countAt H i e * (P.fan _ _ _ _).card),arm_count]
  by_cases left : (H.edge e).1 = i
  · rw [ite_eq_left left,left]
  by_cases right : (H.edge e).2 = i
  · rw [ite_eq_right left,right]
  simp [countAt,left,right]

theorem joint_routed_count (l : P.Laws) (hk : K ∈ P.chords T (Graph.single j))
    (hit : (H.edge j).1 = i ∨ (H.edge j).2 = i) :
    (∑ e ∈ P.treeEdges T ∩ K.val, countAt H i e) = countAt H i (P.chordOf T K) := by
  obtain ⟨ch,on⟩ := P.chordOf_spec l hk
  have eq : P.chordOf T K = j := by simpa [Graph.single] using on
  rw [eq] at ch ⊢
  have out := ch.not_tree l
  obtain ⟨w,u,v,f,g,F,hf,hg⟩ := ch
  have sub : ({f,g} : Finset _) ⊆ P.treeEdges T :=
    insert_subset_iff.mpr ⟨hf,singleton_subset_iff.mpr hg⟩
  have ne : w ≠ i := by
    rintro rfl
    have hu := F.H.ne.symm
    have hv := F.F.ne.symm
    rcases F.E with h|h <;> simp [h,hu,hv] at hit
  rw [F.eq,inter_insert_of_notMem out,inter_eq_right.mpr sub,
    sum_pair (F.F.apart F.H F.E.ne.symm),countAt_link F.F,countAt_link F.H,countAt_link F.E,
    ite_eq_right ne,zero_add,zero_add,add_comm]

theorem HubPlan.joint_count (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hi : i ∈ T) (hit : (H.edge j).1 = i ∨ (H.edge j).2 = i) :
    (∑ e ∈ P.treeEdges T, P.jointCount T i e j) = if j ∈ P.removed T then 1 else 0 := by
  have eq := P.routed_sum T (Graph.single j) (countAt H i)
  simp only [Nat.cast_id] at eq
  rw [sum_congr rfl fun _ hk => joint_routed_count l hk hit] at eq
  rw [sum_congr rfl (fun e _ => P.joint_arm T i e j),sum_add_distrib,eq,
    ← D.hub_count l ev (Graph.single j) i hi]
  rw [occupied,sum_filter]
  simp only [Graph.single,decide_eq_true_eq,sum_ite_eq',countAt,ite_eq_left hit]

/-- At every hub, all original signed terms seen by the physical reader. -/
noncomputable def starPart (P : Model H β) (T : Finset (Fin n))
    (ι : Fin m → Fin k) (R : G.TurnRule M) (x : Transcript n k) (i : Fin n) (e : Fin m) : ℚ :=
  ∑ j : Fin m, (P.jointCount T i e j : ℚ) * R.signs x i false (Fin.castAdd 2 (ι j))

theorem HubPlan.star_sum (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (same : ∀ t, H.edge t = G.edge (ι t)) (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hi : i ∈ T) (hv : i ∈ G.centers M (reported x) U V) :
    (∑ e ∈ P.treeEdges T, P.starPart T ι R x i e) =
      ∑ j ∈ P.removed T, (R.signs x i false (Fin.castAdd 2 (ι j)) : ℚ) := by
  simp only [starPart]
  rw [sum_comm]
  conv => rhs; rw [← univ_inter (P.removed T), ← sum_ite_mem]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,← Nat.cast_sum]
  by_cases hit : (H.edge j).1 = i ∨ (H.edge j).2 = i
  · rw [D.joint_count l ev hi hit]
    split <;> simp
  rw [joint_zero (j := j) (R := R) same c ok hv (fun h => hit h.1)]
  simp

end TriangleFree.Forest.Model

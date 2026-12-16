-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkLeaf
public import TriangleFree.MarkNeed
public import TriangleFree.MarkCreditReference

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g i j : Fin m} {K L : G.Page} {X Y M N : Word m}
variable {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β} {pay : G.Page → Fin m}

omit [Fintype β] in
theorem tips_leaf (sub : ∀ i, X i = true → tint M N i = true)
    (live : tint M N e = true) (full : K ∈ P.fullTips T e X) :
    P.Leaf T M N e K ∧ ∀ i ∈ K.val, i = e ∨ X i = true := by
  obtain ⟨ku,kv⟩ := mem_inter.mp full
  obtain ⟨hk,w,out,f,g,H⟩ := fan_frame (G.links_edge e) (mem_union_left _ ku)
  have gs := (H.fan_iff.mp ku).2.2
  have fs := (H.flip.fan_iff.mp kv).2.2
  refine ⟨⟨hk,?_,w,out,_,_,f,g,H⟩,?_⟩
  · intro i hi
    simp only [H.eq,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact live
    · exact sub _ fs
    exact sub _ gs
  intro i hi
  simp only [H.eq,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr fs
  exact .inr gs

omit [Fintype β] in
/-- If the visible leaf turns are kept together, a hybrid containing
the tree edge cannot have both spokes of any leaf. -/
theorem leaf_safe
    (pairs : ∀ K, P.Leaf T M N e K → ∃ v i j, J v i j ∧ i ∈ K.val ∧ j ∈ K.val)
    (opp : ∀ v i j, J v i j → Opposite M N i j)
    (sub : ∀ i, X i = true → tint M N i = true)
    (together : ∀ K, P.Leaf T M N e K → ∀ v i j, J v i j → i ∈ K.val → j ∈ K.val →
      (X i = M i ∧ X j = M j) ∨ (X i = N i ∧ X j = N j))
    (on : X e = true) : P.fullTips T e X = ∅ := by
  apply eq_empty_of_forall_notMem
  intro K full
  obtain ⟨hk,all⟩ := tips_leaf sub (sub _ on) full
  have hit (i) (hi : i ∈ K.val) : X i = true :=
    (all i hi).elim (fun eq => eq.symm ▸ on) id
  obtain ⟨v,i,j,h,hi,hj⟩ := pairs K hk
  obtain ⟨ne,left,right⟩ := opp v i j h
  have eq := (hit _ hi).trans (hit _ hj).symm
  rcases together K hk v i j h hi hj with ⟨a,b⟩|⟨a,b⟩
  · exact ne (a.symm.trans (eq.trans (b.trans left)))
  exact ne (right.symm.trans (b.symm.trans (eq.symm.trans a)))

/-- If a missing old tree edge appears and has an old chord,
the old other partner makes the whole page visible. -/
theorem HubPlan.idle_of_free (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (live : tint x.1 N e = true) (free : ¬ P.Busy T x.1 N pay e) :
    x.1 e = true ∨ P.routed T x.1 e = ∅ := by
  cases off : x.1 e
  · right
    have ne := (Bool.or_eq_true_iff.mp live).resolve_left (Bool.eq_false_iff.mp off)
    apply eq_empty_of_forall_notMem
    intro K hk
    have vis (i) (hi : i ∈ K.val) : tint x.1 N i = true := by
      cases h : x.1 i
      · rw [R.routed_missing l ev hx px off hk i hi h]
        exact live
      exact Bool.or_eq_true_iff.mpr (.inl h)
    obtain ⟨ch,ek⟩ := mem_routed.mp hk
    obtain ⟨atK,on⟩ := P.chordOf_spec l ch
    obtain ⟨w,u,v,f,g,H,hf,hg⟩ := atK
    have sight : P.Sight T x.1 N K :=
      ⟨mem_chords.mpr ⟨(mem_chords.mp ch).1,w,u,v,_,f,g,H,hf,hg,vis _ H.mem⟩,vis⟩
    exact free ⟨K,sight,he,ek,.inr ⟨off,ne,on⟩⟩
  exact .inl rfl

end TriangleFree.Forest.Model

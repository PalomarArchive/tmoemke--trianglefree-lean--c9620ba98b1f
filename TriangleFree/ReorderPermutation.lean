-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReorderPrefix

@[expose] public section

/-!
Arbitrary cuts of a tied block. All hypotheses except the permutation
and the selected visit refer to the original two boundary tables.
An exchange to an earlier mark toggles that mark directly. Its erased
partner cannot be chosen, since both words have zero there.
-/
namespace TriangleFree.Dual.Reorder
open ParitySites

variable {m d : ℕ} {S : Finset (Word m)} {F H : Word m → ℝ} {X Y : Word m}
    {P : Fin d → Finset (Fin m)} {a : Prices ℝ d} {b : Word d}
    {L R K : List (ParitySite m)} {s t : ParitySite m}

private theorem cut_feeds (pair : L.Pairwise ParitySite.Apart)
    (order : L.Perm (R ++ K)) (ht : t ∈ L)
    {k : Fin m} (child : k = t.i ∨ k = t.j)
    (diff : project R X k ≠ project R Y k) : Feeds K k t.i := by
  obtain ⟨prior,_,across⟩ := List.pairwise_append.mp (pair_perm pair order)
  rcases List.mem_append.mp (order.mem_iff.mp ht) with before | after
  · rcases child with rfl | rfl
    · exact .inl ⟨rfl,fun u hu => ⟨(across t before u hu).1,(across t before u hu).2.1⟩⟩
    exact (diff ((simultaneous prior X t before).2.trans
      (simultaneous prior Y t before).2.symm)).elim
  exact .inr ⟨t,after,rfl,child⟩

theorem permuted_pair (pair : L.Pairwise ParitySite.Apart)
    (ex : Exchange S F) (post : FiberMax S F (project L) H)
    (both : ∀ s ∈ L, ∀ t, s.i ∈ P t ↔ s.j ∈ P t)
    (nonneg : ∀ t, 0 ≤ a t) (cap : ∀ k, height P a k ≤ height P a s.i)
    (top : ∀ k, height P a k = height P a s.i → ∃ t ∈ L, k = t.i ∨ k = t.j)
    (hx : MaxWord S (withFees F P b a) X) (hy : MaxWord S (withFees F P b a) Y)
    (rx : Clear P b a X s.i) (ry : Clear P b a Y s.i) (diff : X s.i ≠ Y s.i)
    (free : ∀ t ∈ L, s.i ≠ t.i → ∀ A ∈ S.image (project L),
      flip A s.i t.i ∈ S.image (project L) → H (flip A s.i t.i) ≠ H A)
    (order : L.Perm (R ++ K)) (hs : s ∈ K) :
    project R X ∈ S.image (project R) ∧
    project R X s.i = X s.i ∧ project R X s.j = X s.j ∧
    flip (project R X) s.i s.j ∈ S.image (project R) ∧
    score R S F (flip (project R X) s.i s.j) = score R S F (project R X) := by
  obtain ⟨_,rest,across⟩ := List.pairwise_append.mp (pair_perm pair order)
  have old (t) (ht : t ∈ R) := both t (order.mem_iff.mpr (List.mem_append_left _ ht))
  have later (t) (ht : t ∈ K) := both t (order.mem_iff.mpr (List.mem_append_right _ ht))
  have left (U : Word m) : project R U s.i = U s.i := outside (fun t ht =>
    ⟨(across t ht s hs).1.symm,(across t ht s hs).2.2.1.symm⟩) U
  have right : project R X s.j = X s.j := outside (fun t ht =>
    ⟨(across t ht s hs).2.1.symm,(across t ht s hs).2.2.2.symm⟩) X
  obtain ⟨c,bits⟩ := retarget b old
  have pre := fiber R S F
  have px := project_peak pre bits hx
  have py := project_peak pre bits hy
  have clear (U : Word m) (r : Clear P b a U s.i) : Clear P c a (project R U) s.i :=
    fun t hi ha => by rw [bits]; exact r t hi ha
  obtain ⟨k,ne,dk,h,_,turn,_,fx,_⟩ := highest_exchange (exchange R ex) nonneg cap px py
    (clear X rx) (clear Y ry) (by rwa [left,left])
  refine ⟨px.1,left X,right,?_⟩
  by_cases eq : k = s.j
  · subst k
    exact ⟨turn.2.1,fx⟩
  obtain ⟨t,ht,child⟩ := top k h
  have feed := cut_feeds pair order ht child dk
  obtain ⟨neq,projected⟩ := flip_other rest hs ne.symm eq feed
  have suffix := cut_fiber pair order pre post
  rw [project_cut pair order,← Finset.image_image] at free
  exfalso
  refine free t ht neq _ (Finset.mem_image_of_mem _ px.1) ?_ ?_
  · rw [← projected]
    exact Finset.mem_image_of_mem _ turn.2.1
  rw [← projected,attains suffix later turn.2,attains suffix later px,fx]

end TriangleFree.Dual.Reorder

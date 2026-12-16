-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackSlot
public import TriangleFree.JointRoute
public import TriangleFree.JointSize
public import TriangleFree.SpanTip

@[expose] public section

/-! A reader needs only the endpoints and the internal tip turns, all
in the original edge numbering. In particular there is no assumption
of a globally feasible completion or a realized hybrid word. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T U V : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {D : BookTrack n m}


def trackAt (ι : Fin m → Fin k) (j : Fin m) := Fin.castAdd 2 (ι j)

theorem trackAt_inj (inj : Function.Injective ι) : Function.Injective (trackAt ι) :=
  fun _ _ h => inj (Fin.castAdd_injective _ _ h)

variable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n k) (e : ↥(P.treeEdges T))

noncomputable def tipTerm (v : Fin n) (b : Fin 2) (j : Fin m) : ℤ :=
  if j ∈ P.bookSpokes T (fun _ => true) e.val then
    selected (G.slots (G.double M) false v) (starSlots (answer x v) false)
      (R.turns x v false) (J.tipGroup ι e) (J.tipBits Z e v)
      (R.signs x v false) (trackAt ι j) b
  else 0

/-- All four conditions are on individual incidences or a single
internal turn. The partial successor relation in the track includes
any additional joins chosen at the hubs or centered pages. -/
structure Traces (D : BookTrack n m) : Prop where
  left : ∀ v ∈ T, ∀ j, D.term (firstPort v) j = P.hubTerm T ι R x e.val v j
  right : ∀ v ∈ T, ∀ j, D.term (secondPort v) j = 0
  tips : ∀ v ∉ T, ∀ b j, D.term (trackPort v b) j = J.tipTerm ι R Z x e v b j
  pair : ∀ v ∉ T, ∀ i ∈ P.bookSpokes T (fun _ => true) e.val,
    ∀ j ∈ P.bookSpokes T (fun _ => true) e.val,
      G.slots (G.double M) false v (trackAt ι i) ≠ starSlots (answer x v) false (trackAt ι i) →
      R.turns x v false (trackAt ι i) = trackAt ι j → D.index i = D.index j

variable {J ι R Z x e}
namespace Traces
variable (trace : J.Traces ι R Z x e D) (inj : Function.Injective ι)
    (same : ∀ i, H.edge i = G.edge (ι i)) (l : P.Laws)
    (c : G.Completed M (P.bookSites T (.inl e)) V x z) (ok : G.Admissible M z)
include trace

include same l c ok in
theorem hubs : D.Hubs P T e.val (M ∘ ι) (reported x ∘ ι) := by
  intro i hi j
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp e.property
  have ht : i ∈ T := by rcases hi with rfl|rfl <;> assumption
  have hl : (H.edge e.val).1 ∈ G.centers M (reported x) (P.bookSites T (.inl e)) V :=
    mem_union_left _ (mem_union_left _ (mem_insert_self ..))
  have hr : (H.edge e.val).2 ∈ G.centers M (reported x) (P.bookSites T (.inl e)) V :=
    mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
  refine ⟨?_,trace.right i ht j⟩
  rw [trace.left i ht]
  split
  · rename_i h
    simp only [trackLoad,Nat.cast_add]
    rcases hi with rfl|rfl
    · exact hubTerm_abs l same c ok e.property (H.links_edge e.val) hl hr h
    exact hubTerm_abs l same c ok e.property (H.links_edge e.val).symm hr hl h
  rename_i h
  rw [hubTerm_zero same c ok hl hr (not_ne_iff.mp h),abs_zero]

include inj in
theorem tip_sum {A : Finset (Fin m)} (out : v ∉ T) (b : Fin 2)
    (t : Fin (k+2) → Fin m) (idx : ∀ j, t (trackAt ι j) = D.index j) :
    Trails.net D.src D.dst A {trackPort v b} = ∑ i ∈ J.tipGroup ι e,
      if t i ∈ A then selected (G.slots (G.double M) false v) (starSlots (answer x v) false)
        (R.turns x v false) (J.tipGroup ι e) (J.tipBits Z e v) (R.signs x v false) i b
        else 0 := by
  rw [D.ends,sum_filter,← sum_subset (subset_univ (P.bookSpokes T (fun _ => true) e.val))
    (fun j _ hj => by simp [trace.tips v out,tipTerm,hj])]
  have group : J.tipGroup ι e = (P.bookSpokes T (fun _ => true) e.val).image (trackAt ι) := rfl
  rw [group,sum_image (trackAt_inj inj).injOn]
  exact sum_congr rfl fun j hj => by rw [trace.tips v out,tipTerm,ite_eq_left hj,idx,group]

theorem tip_pairs (out : v ∉ T) (t : Fin (k+2) → Fin m)
    (idx : ∀ j, t (trackAt ι j) = D.index j) :
    ∀ i ∈ J.tipGroup ι e,
      G.slots (G.double M) false v i ≠ starSlots (answer x v) false i →
      R.turns x v false i ∈ J.tipGroup ι e → t (R.turns x v false i) = t i := by
  intro i hi ne hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,eq⟩ := mem_image.mp hj
  rw [← eq]
  exact (idx q).trans ((trace.pair v out p hp q hq ne eq.symm).symm.trans (idx p).symm)

end Traces
end TriangleFree.Forest.Model.BookGates

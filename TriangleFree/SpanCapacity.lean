-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanEnvelope
public import TriangleFree.TrackPlace

@[expose] public section

/-! Pair preservation at one of the two hubs gives an injection of the
selected incidences into the two old positions. This works even when
the other endpoint uses a different rule. -/
namespace TriangleFree.Forest.Model
open Graph Finset Wiring BookGates Query LocalTurn
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x z : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {u v : Fin n} {e i j : Fin m} {R : G.TurnRule M} {E : Type}
    {U V : Finset (Fin n)} {t : Fin m → E}

def CapAt (P : Model H β) (e : Fin m) (X : Word m) (v : Fin n) : Prop :=
  ((P.envelope e).filter (fun i => AtSite H i v ∧ X i = true)).card ≤ 2

def HeldSide (P : Model H β) (e : Fin m) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (x : Transcript n k) (tag : Fin m → E) (v : Fin n) : Prop :=
  ∀ i ∈ P.envelope e, ∀ j ∈ P.envelope e,
    G.slots (G.double M) false v (trackAt ι i) ≠ starSlots (answer x v) false (trackAt ι i) →
    R.turns x v false (trackAt ι i) = trackAt ι j → tag i = tag j

omit [Fintype β] in
theorem HeldSide.cap [DecidableEq E] (h : P.HeldSide e ι R x t v)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (read : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) (A : Finset E) :
    P.CapAt e (blend (M ∘ ι) (reported x ∘ ι) t A) v := by
  let X := G.slots (G.double M) false v
  let Y := starSlots (answer x v) false
  let f := R.turns x v false
  let g := trackAt ι
  let D := (P.envelope e).filter (fun i => AtSite H i v ∧
    blend (M ∘ ι) (reported x ∘ ι) t A i = true)
  have ht := (R.motion hm read ok hv false).1
  have act (i) (hi : i ∈ D) : if t i ∈ A then Y (g i) = true else X (g i) = true := by
    obtain ⟨_,hit,sel⟩ := mem_filter.mp hi
    rw [AtSite,same] at hit
    simp only [X,Y,g,trackAt,G.star_old,G.star_new (read.coherence ok) read.legal
      (answer_mem (read.queried hv)),ite_eq_left hit,blend,Function.comp_apply] at sel ⊢
    split <;> simpa only [*,↓reduceIte] using sel
  have blue (i) (hi : i ∈ D) (absent : X (g i) ≠ true) :
      t i ∈ A ∧ X (g i) ≠ Y (g i) ∧ Y (g i) = true := by
    by_cases hit : t i ∈ A
    · have a := (ite_eq_left hit : (if t i ∈ A then Y (g i) = true else X (g i) = true) =
          (Y (g i) = true)) ▸ act i hi
      exact ⟨hit,fun eq => absent (eq.trans a),a⟩
    exact (absent (by simpa only [hit,ite_false] using act i hi)).elim
  have fresh (i) (hi : i ∈ D) (absent : X (g i) ≠ true) (j) (hj : j ∈ D) : f (g i) ≠ g j := by
    intro turn
    obtain ⟨hit,ne,_⟩ := blue i hi absent
    have eq := h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne turn
    have a : Y (g j) = true := by simpa only [← eq,hit,ite_true] using act j hj
    have reverse : Y (f (g i)) = X (g i) := (ht.turn _ ne).2.1
    rw [turn] at reverse
    exact absent (reverse.symm.trans a)
  have inj' : Function.Injective g := trackAt_inj inj
  have count : D.card ≤ (picked X).card := by
    apply card_le_card_of_injOn (fun i => oldEnd X f (g i))
    · intro i hi
      change oldEnd X f (g i) ∈ picked X
      rw [picked_iff,oldEnd]
      split
      · assumption
      next a =>
        obtain ⟨_,ne,on⟩ := blue i hi a
        exact (ht.turn _ ne).1.trans on
    intro i hi j hj eq
    simp only [oldEnd] at eq
    split at eq <;> split at eq
    · exact inj' eq
    · exact (fresh j hj (by assumption) i hi eq.symm).elim
    · exact (fresh i hi (by assumption) j hj eq).elim
    next a b =>
      have ai : f (f (g i)) = g i := (ht.turn _ (blue i hi a).2.1).2.2.1
      have bj : f (f (g j)) = g j := (ht.turn _ (blue j hj b).2.1).2.2.1
      exact inj' (ai.symm.trans ((congrArg f eq).trans bj))
  exact count.trans_eq ht.two

namespace BookGates.Located
variable {a b : Fin n} {own : Fin m → Fin n} {J : P.BookGates T own a b}
    {Z : J.panel.State} {q : ↥(P.treeEdges T)} {f g : Fin m → Fin (n+n)}
    {allow : Fin n → Fin m → Fin m → Prop}
    (inj : Function.Injective ι) (hm : G.Feasible M)
    (read : G.Completed M (P.bookSites T (.inl q)) ∅ x z) (ok : G.Admissible M z)
    (w : Located R ι x (P.bookSites T (.inl q)) ∅ f g (P.envelope q.val)
      (J.location ι R Z x q))

include w hm

theorem held_side (hv : trackHub H q.val v)
    (allowedPair : ∀ i ∈ P.envelope q.val, ∀ j ∈ P.envelope q.val, allow v i j) :
    P.HeldSide q.val ι R x (linkTrack R ι f g allow inj read ok).index v := by
  have hv' : v ∈ G.centers M (reported x) (P.bookSites T (.inl q)) ∅ :=
    mem_union_left _ (mem_union_left _ (mem_insert.mpr (hv.imp_right mem_singleton.mpr)))
  intro i hi j hj ch turn
  exact w.pair inj hm read ok hv' ch turn hi hj (allowedPair i hi j hj) (allowedPair j hj i hi)
    ((J.location_hub ι R Z x q hv i).trans (J.location_hub ι R Z x q hv j).symm)

theorem held_at (allowedPair : ∀ v, trackHub H q.val v →
    ∀ i ∈ P.envelope q.val, ∀ j ∈ P.envelope q.val, allow v i j) :
    P.HeldAt q.val ι R x (linkTrack R ι f g allow inj read ok).index :=
  fun _ hv => w.held_side inj hm read ok hv (allowedPair _ hv)

end BookGates.Located
end TriangleFree.Forest.Model

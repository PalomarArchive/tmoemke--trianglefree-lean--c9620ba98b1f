-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackPhysical
public import TriangleFree.MarkCap
public import TriangleFree.MarkMate

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring BookGates
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {u v : Fin n} {e i j : Fin m} {R : G.TurnRule M} {E : Type}

noncomputable def envelope (P : Model H β) (e : Fin m) :=
  insert e ((P.T.filter (fun K => e ∈ K.val)).biUnion fun K => K.val)

omit [Fintype β] in
theorem mem_envelope :
    i ∈ P.envelope e ↔ i = e ∨ ∃ K ∈ P.T, e ∈ K.val ∧ i ∈ K.val := by
  simp only [envelope,mem_insert,mem_biUnion,mem_filter,and_assoc]

omit [Fintype β] in
theorem spoke_envelope {X : Word m} (h : i ∈ P.bookSpokes T X e) : i ∈ P.envelope e := by
  obtain ⟨_,_,_,K,hk,rfl⟩ := mem_bookSpokes.mp h
  obtain ⟨ht,_,_,_,_,_,F,_⟩ := mem_fan.mp hk
  exact mem_envelope.mpr (.inr ⟨K,ht,F.mem,F.spoke_id.symm ▸ F.turn.mem⟩)

/-- Preserve internal turns at each hub of this book, including its
auxiliary partners. No relation between labels at different books. -/
def HeldAt (P : Model H β) (e : Fin m) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (x : Transcript n k) (tag : Fin m → E) : Prop :=
  ∀ v, trackHub H e v → ∀ i ∈ P.envelope e, ∀ j ∈ P.envelope e,
    G.slots (G.double M) false v (trackAt ι i) ≠ starSlots (answer x v) false (trackAt ι i) →
    R.turns x v false (trackAt ι i) = trackAt ι j → tag i = tag j

end TriangleFree.Forest.Model

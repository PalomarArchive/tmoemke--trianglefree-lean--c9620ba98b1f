-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleMap
public import TriangleFree.SpanEnvelope

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Query TurnPath
open scoped Classical
variable {n m k : ℕ} {G : Graph n k} {H : Graph n m} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k} {ι : Fin m → Fin k}
    {R : G.TurnRule M} {x z : Transcript n k} {U V : Finset (Fin n)}
    {r i j p : Fin m} {u v : Fin n}

omit [Fintype β] in
theorem envelope_ends (hv : ¬ trackHub H r v) (hi : i ∈ P.envelope r) (ai : AtSite H i v) :
    H.Links i (H.edge r).1 v ∨ H.Links i (H.edge r).2 v := by
  rcases mem_envelope.mp hi with rfl|⟨K,_,hr,hit⟩
  · exact (hv (ai.imp Eq.symm Eq.symm)).elim
  obtain ⟨w,f,g,F,L,eq⟩ := (H.links_edge r).spokes K hr
  simp only [eq,mem_insert,mem_singleton] at hit
  rcases hit with rfl|rfl|rfl
  · exact (hv (ai.imp Eq.symm Eq.symm)).elim
  · exact .inl (((site_ends F ai).resolve_left (fun h => hv (.inl h))).symm ▸ F)
  exact .inr (((site_ends L ai).resolve_left (fun h => hv (.inr h))).symm ▸ L)

omit [Fintype β] in
theorem envelope_mate (hv : ¬ trackHub H r v)
    (hi : i ∈ P.envelope r) (hj : j ∈ P.envelope r) (hp : p ∈ P.envelope r)
    (ai : AtSite H i v) (aj : AtSite H j v) (ap : AtSite H p v)
    (ne : i ≠ j) (neq : i ≠ p) : j = p := by
  rcases envelope_ends hv hi ai with a|a <;>
    rcases envelope_ends hv hj aj with b|b <;>
    rcases envelope_ends hv hp ap with c|c <;>
    first | exact b.unique c | exact (ne (a.unique b)).elim | exact (neq (a.unique c)).elim

/-- At the two hubs and the external tips use only physical turns.
An internal tip has just two possible edges. There we can also join
two changes of the same color if their signs at the tip differ. -/
def Pass (P : Model H β) (T : Finset (Fin n)) (r : Fin m) (ι : Fin m → Fin k)
    (R : G.TurnRule M) (x : Transcript n k) (v : Fin n) (i j : Fin m) : Prop :=
  i ∈ P.envelope r ∧ j ∈ P.envelope r ∧ AtSite H i v ∧ AtSite H j v ∧ i ≠ j ∧
  (trackHub H r v ∨ v ∉ T → R.turns x v false (trackAt ι i) = trackAt ι j ∧
    R.turns x v false (trackAt ι j) = trackAt ι i)

omit [Fintype β] in
theorem Pass.reverse (h : Pass P T r ι R x v i j) : Pass P T r ι R x v j i := by
  obtain ⟨a,b,c,d,ne,f⟩ := h
  exact ⟨b,a,d,c,ne.symm,fun hv => (f hv).symm⟩

omit [Fintype β] in
theorem Pass.unique (inj : Function.Injective ι) (h : Pass P T r ι R x v i j)
    (q : Pass P T r ι R x v i p) : j = p := by
  obtain ⟨hi,hj,ai,aj,ne,f⟩ := h
  obtain ⟨_,hp,_,ap,neq,g⟩ := q
  by_cases hv : trackHub H r v
  · exact trackAt_inj inj ((f (.inl hv)).1.symm.trans (g (.inl hv)).1)
  exact envelope_mate hv hi hj hp ai aj ap ne neq

end TriangleFree.Forest.Model.BookGates

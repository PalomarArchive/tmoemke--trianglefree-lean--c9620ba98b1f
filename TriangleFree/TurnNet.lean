-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnDemand
public import TriangleFree.TurnViewPage

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}

noncomputable def density (M : Word m) (K : TurnKey n m) (v : Fin n) : ℕ :=
  ∑ i, G.multAt M (reported K.2) K.1 i v

structure Orientable (M : Word m) (K : TurnKey n m) : Prop where
  few : (univ.filter fun v => Odd (G.density M K v)).card ≤ 2
  net : Net (G.density M K) (G.demand M K)

theorem density_eq (ok : G.starOK x) (hK : K ∈ G.views M x v) (u : Fin n) :
    G.density M K u = ∑ i, G.multAt M (reported x) K.1 i u := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ K.1
  · simp only [multAt,G.view_report ok hK hi]
  simp [multAt,hi]

theorem view_region (hK : K ∈ G.views M x v) (hv : innerQuery x v) :
    innerQuery K.2 v := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hK
  obtain ⟨t,ma⟩ := G.mem_through.mp ha
  exact ⟨_,mem_filter.mpr ⟨answer_mem hv,t.refl.sub ma⟩⟩

theorem demand_at (coh : Coherent x) (hK : K ∈ G.views M x v) (hv : innerQuery x v) :
    G.demand M K v = ∑ i ∈ K.1, G.raw M x v i := by
  rw [demand,ite_eq_left (G.view_region hK hv)]
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hK
  obtain ⟨t,ma⟩ := G.mem_through.mp ha
  simp only [view,raw,G.view_answer coh A (t.refl.sub ma) hv]

/-- The arithmetic tests on a completed component determine a feasible
net using only its own edge set and answers at its own vertices. -/
theorem orientation_data (ok : G.starOK x) (coh : Coherent x) (sc : G.Screen M x)
    (ha : A ∈ G.through M (reported x) v)
    (done : ∀ u ∈ component (G.unionAdj M (reported x)) A, innerQuery x u) :
    G.Orientable M (G.view M A x) := by
  let R := G.unionAdj M (reported x)
  let S := component R A
  let W := G.view M A x
  have t := (G.mem_through.mp ha).1
  have haveA : W ∈ G.views M x v := mem_image.mpr ⟨A,ha,rfl⟩
  have cols (u) : G.density M W u = multi (G.paint M) (G.paint (reported x)) (Link R A) S u :=
    (G.density_eq ok haveA u).trans (G.multAt_col M _ R A u)
  have out (u) (away : u ∉ S) : G.density M W u = 0 :=
    (G.density_eq ok haveA u).trans (G.multAt_out M _ R A away)
  have silent (u) (away : u ∉ S) : G.demand M W u = 0 := by
    refine ite_eq_right ?_
    rintro ⟨a,ma⟩
    exact away (mem_filter.mp ma).2
  have here (u) (pos : u ∈ S) : G.demand M W u = G.reportNet M R A u (answer x u) :=
    G.view_demand coh pos (done u pos)
  have inside (u) (odd : Odd (G.density M W u)) : u ∈ S := by
    by_contra away
    rw [out u away] at odd
    exact (by decide : ¬Odd (0 : ℕ)) odd
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ (sc.paired A t done)
    apply card_le_card
    intro u hu
    have hu' : Odd (G.density M W u) := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨inside u hu',Nat.odd_iff.mp ((cols u) ▸ hu')⟩
  · intro u odd
    have pos := inside u odd
    rw [here u pos]
    exact (sc.nets A t done u pos _ (answer_mem (done u pos))).1 (by rwa [← cols u])
  · intro u even
    by_cases pos : u ∈ S
    · rw [here u pos]
      exact (sc.nets A t done u pos _ (answer_mem (done u pos))).2 (by rwa [← cols u])
    exact silent u pos
  · rw [← sum_subset (subset_univ S) (fun u _ hu => silent u hu),sum_congr rfl here]
    exact sc.zero A t (answer x) (fun u hu => answer_mem (done u hu))

variable {G}

theorem Completed.coherence (c : G.Completed M U V x z) (ok : G.Admissible M z) :
    Coherent x := fun v a b ha hb => ok.coherent v a b (c.inside ha) (c.inside hb)

theorem Completed.queried (c : G.Completed M U V x z)
    (hv : v ∈ G.centers M (reported x) U V) : innerQuery x v :=
  c.closed v (G.in_region hv (mem_insert_self ..))

theorem Completed.orientable (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) (hK : K ∈ G.views M x v) : G.Orientable M K := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hK
  exact G.orientation_data c.legal (c.coherence ok) c.screens ha (c.oriented hv ha).1

end TriangleFree.Graph

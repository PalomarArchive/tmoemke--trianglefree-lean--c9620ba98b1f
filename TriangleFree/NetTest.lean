-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetBlocks
public import TriangleFree.SignReplay

@[expose] public section

/-! A closed first-copy component can read its net at every vertex from
the labels of a single star. No condition is imposed on unfinished
components, whose edge sets and multiplicities may still change. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {B : DoubleWord n m}

noncomputable def reportNet (M : Word m) (R : Fin n → Fin n → Prop)
    (A : Finset (Fin n)) (x : Fin n) (a : Star m) : ℤ :=
  ∑ i with linkAt false x i ∈ G.block false R A, G.readSign (G.double M) x a false i

def netOK (M : Word m) (s : Finset (Fin n × Star m)) : Prop :=
  let R := G.unionAdj M (reported s)
  ∀ A, Tri R A → (∀ v ∈ component R A, innerQuery s v) →
  ∀ x ∈ component R A, ∀ a, (x,a) ∈ s →
    let z := G.reportNet M R A x a
    let d := multi (G.paint M) (G.paint (reported s)) (Link R A) (component R A) x
    (Odd d → z = 1 ∨ z = -1) ∧ (¬Odd d → z = 0)

theorem netOK_of_fibers {π : DLink n m → Finset (DLink n m)} (hb : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3)
    (replay : G.Replay π (G.double M) B
      (G.decoded (G.double M) (G.encodeStar hb tags)))
    (degree : ∀ (A : Finset (Fin n)) (x : Fin n), let R := G.unionAdj M (first B)
      Tri R A → G.componentDegree (G.double M) B π
        (G.block false R A) (false,x) =
        multi (G.paint M) (G.paint (first B)) (Link R A) (component R A) x)
    (fiber : ∀ (A : Finset (Fin n)), let R := G.unionAdj M (first B)
      Tri R A → ∀ e, π e = G.block false R A ↔ e ∈ G.block false R A)
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s) :
    G.netOK M s := by
  intro A t closed x hx a ha
  obtain ⟨tri,vertices,links,painted⟩ := G.closed_agree hb tags r t closed
  let c := G.block false (G.unionAdj M (first B)) A
  have eq : G.block false (G.unionAdj M (reported s)) A = c := by
    unfold c block
    rw [links]
  have deg : G.componentDegree (G.double M) B π c (false,x) =
      multi (G.paint M) (G.paint (reported s)) (Link (G.unionAdj M (reported s)) A)
        (component (G.unionAdj M (reported s)) A) x := by
    rw [degree A x tri,vertices,links]
    simp only [multi,count,painted x hx]
  have sign : G.reportNet M (G.unionAdj M (reported s)) A x a =
      componentNet π
        (G.decoded (G.double M) (G.encodeStar hb tags)) c (false,x) := by
    rw [reportNet,eq,← r _ _ ha,componentNet]
    refine sum_congr ?_ (fun _ _ => rfl)
    exact filter_congr fun i _ => (fiber A tri (linkAt false x i)).symm
  dsimp only
  rw [← deg,sign]
  exact ⟨replay.nets.active _ _,replay.nets.off _ _⟩

theorem netOK_encode (_hm : G.Feasible M) (hb : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3)
    (replay : G.Replay (G.partitionNet (G.double M) B) (G.double M) B
      (G.decoded (G.double M) (G.encodeStar hb tags)))
    (degree : ∀ (A : Finset (Fin n)) (x : Fin n), let R := G.unionAdj M (first B)
      Tri R A → G.componentDegree (G.double M) B (G.partitionNet (G.double M) B)
        (G.block false R A) (false,x) =
        multi (G.paint M) (G.paint (first B)) (Link R A) (component R A) x)
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s) :
    G.netOK M s := by
  refine G.netOK_of_fibers hb tags replay degree ?_ r
  intro A _ tri e
  have seed : Tri (G.unionAdj (side (G.double M) false) (side B false)) A := by
    simpa only [side,Bool.false_eq_true,↓reduceIte,G.first_double] using tri
  simpa only [side,Bool.false_eq_true,↓reduceIte,G.first_double] using
    G.block_fiber (G.double M) B false A seed e

end TriangleFree.Graph

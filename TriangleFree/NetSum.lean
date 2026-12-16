-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetTest
public import TriangleFree.NetFirst

@[expose] public section

/-! The sum of a completed component's reported nets is zero. Every
doubled site omitted by this local test has degree zero in the block,
so the global row identity applies without any boundary contribution. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

def zeroOK (M : Word m) (s : Finset (Fin n × Star m)) : Prop :=
  let R := G.unionAdj M (reported s)
  ∀ A, Tri R A → ∀ f : Fin n → Star m, (∀ v ∈ component R A, (v,f v) ∈ s) →
    ∑ x ∈ component R A, G.reportNet M R A x (f x) = 0

theorem block_sum_zero {X Y : DoubleWord n m} {π : DLink n m → Finset (DLink n m)}
    {z : Signals n m} (replay : G.Replay π X Y z)
    (R : Fin n → Fin n → Prop) (A : Finset (Fin n))
    (fiber : ∀ e, π e = G.block false R A ↔ e ∈ G.block false R A) :
    ∑ x ∈ component R A, componentNet π z (G.block false R A) (false,x) = 0 := by
  let c := G.block false R A
  let S := (component R A).image (Prod.mk false)
  have both (e : DLink n m) (he : π e = c) : (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S := by
    have mem := (fiber e).mp he
    rcases e with ⟨b,i⟩|⟨v,u⟩
    · obtain ⟨rfl,l⟩ := (G.block_mem _ _ _ _ _).mp mem
      exact ⟨mem_image.mpr ⟨_,l.vertices.1,rfl⟩,mem_image.mpr ⟨_,l.vertices.2,rfl⟩⟩
    · exact (G.block_slack _ _ _ _ _ mem).elim
  have off (x : DSite n) (_ : x ∈ univ) (hx : x ∉ S) : componentNet π z c x = 0 := by
    apply replay.nets.off
    have zero : G.componentDegree X Y π c x = 0 := by
      refine sum_eq_zero fun e he => ?_
      obtain ⟨a,b⟩ := both e (mem_filter.mp he).2
      exact G.ld_out X Y e x (fun eq => hx (eq.symm ▸ a)) (fun eq => hx (eq.symm ▸ b))
    rw [zero]
    decide
  have eq := sum_subset (subset_univ S) off
  rw [replay.nets.row,show S = (component R A).image (Prod.mk false) from rfl,sum_image] at eq
  · exact eq
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

theorem zeroOK_encode {M : Word m} {B : DoubleWord n m} (hb : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3)
    (replay : G.Replay (G.firstPartition (G.double M) B) (G.double M) B
      (G.decoded (G.double M) (G.encodeStar hb tags)))
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s) :
    G.zeroOK M s := by
  intro A t f answers
  have closed (x) (hx : x ∈ component (G.unionAdj M (reported s)) A) :
      innerQuery s x := ⟨f x, answers x hx⟩
  obtain ⟨tri,vertices,links,_⟩ := G.closed_agree hb tags r t closed
  let R := G.unionAdj M (first B)
  let π := G.firstPartition (G.double M) B
  have fiber (e : DLink n m) : π e = G.block false R A ↔ e ∈ G.block false R A := by
    have seed : Tri (G.unionAdj (first (G.double M)) (first B)) A := by
      rwa [first_double]
    simpa only [first_double] using G.first_fiber (G.double M) B A seed e
  have zero := G.block_sum_zero replay R A fiber
  have eq : G.block false (G.unionAdj M (reported s)) A = G.block false R A := by
    unfold R block
    rw [links]
  change component R A = _ at vertices
  rw [vertices] at zero
  refine Eq.trans (sum_congr rfl ?_) zero
  intro x hx
  rw [reportNet,eq,← r _ _ (answers x hx),componentNet]
  refine sum_congr ?_ (fun _ _ => rfl)
  exact filter_congr fun i _ => (fiber (linkAt false x i)).symm

end TriangleFree.Graph

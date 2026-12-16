-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareTerminal
public import TriangleFree.ProbeTrailWitness

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {x : Word m × β} {pay : G.Page → Fin m}

/-- A single check on every collection of trails with distinct starts
and distinct ends works for all laminar tests. No agreement on a
grouping with any other gate is required. -/
theorem HubPlan.gate_trails {E : Type} [DecidableEq E]
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (J : P.Gate T own a b e (projectAt G e))
    {B : Word (n+n)} (ref : P.Labels T e x.1 B)
    (src dst : E → Fin (n+n)) (I : Finset E) (cost : E → ℚ) {c : ℚ}
    (total : c ≤ ∑ t ∈ I, cost t)
    (single : ∀ A ⊆ I, A.Nonempty → Set.InjOn src A → Set.InjOn dst A →
      ∃ (Y : Word m) (D : Word (n+n)), P.Room T e Y ∧ P.Labels T e Y D ∧
        Trails.Realizes src dst A (ParitySites.project (projectAt G e) B)
          (ParitySites.project (projectAt G e) D) ∧
        (∑ t ∈ A, cost t) ≤ P.quoted T own a b e Y - P.quoted T own a b e x.1) :
    Trails.Pays src dst I J.S (ParitySites.project (projectAt G e) B) J.F c := by
  apply Trails.pays_of_additive cost total
  intro _ _ A sub block
  obtain ⟨Y,D,room,labels,net,le⟩ :=
    single A sub block.nonempty block.sources block.targets
  obtain ⟨mem,bd⟩ := R.gate_change l ev hx px he J ref room labels
  exact ⟨_,mem,net,le.trans bd⟩

end TriangleFree.Forest.Model

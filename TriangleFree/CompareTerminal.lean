-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareBoundary
public import TriangleFree.CompareOld

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {x : Word m × β} {pay : G.Page → Fin m}
variable {B D : Word (n+n)}

noncomputable def quoted (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (X : Word m) : ℚ :=
  P.oldSpokes T own X e - P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
    P.credit T a b e X

def Room (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (X : Word m) : Prop :=
  let U := P.fan T X e (G.edge e).1
  let V := P.fan T X e (G.edge e).2
  U.card + (X e).toNat ≤ 2 ∧ V.card + (X e).toNat ≤ 2 ∧
    (0 < (P.routed T X e).card → U.card ≤ 1 ∨ V.card ≤ 1)

theorem HubPlan.room_of_degree (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (cap : ∀ i, G.degree X i ≤ 2) : P.Room T e X :=
  ⟨R.fan_cap l ev cap he (G.links_edge e),R.fan_cap l ev cap he (G.links_edge e).symm,
    R.routed_room l ev cap he (G.links_edge e)⟩

theorem HubPlan.gate_lower (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (J : P.Gate T own a b e (projectAt G e))
    (room : P.Room T e X) (labels : P.Labels T e X B) :
    ParitySites.project (projectAt G e) B ∈ J.S ∧
      P.quoted T own a b e X ≤ J.F (ParitySites.project (projectAt G e) B) := by
  obtain ⟨p,U,V,hf,le⟩ := R.block_gain l ev he room.1 room.2.1 room.2.2
  obtain ⟨mem,bd⟩ := J.bound _ _ ((R.boundary_iff l ev he labels (p,U,V)).mpr hf)
  refine ⟨mem,le_trans ?_ bd⟩
  simp only [pieceValue,quoted]
  linarith only [le]

theorem HubPlan.gate_equal (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (J : P.Gate T own a b e (projectAt G e))
    (labels : P.Labels T e x.1 B) :
    ParitySites.project (projectAt G e) B ∈ J.S ∧
      J.F (ParitySites.project (projectAt G e) B) = P.quoted T own a b e x.1 := by
  obtain ⟨mem,le⟩ := R.gate_lower l ev he J (R.room_of_degree l ev he (optimal_cap hx)) labels
  refine ⟨mem,le_antisymm ?_ le⟩
  obtain ⟨Z,hb,eq⟩ := J.attained _ mem
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  have bound := R.reference_upper l ev hx px assign he _ _ _ ((R.boundary_iff l ev he labels Z).mp hb)
  rw [← eq,quoted,R.old_credit l ev hx px he assign,pieceValue]
  linarith only [bound]

/-- Every hybrid satisfying the local capacity conditions can be tested
against the same reference gate, even if it fills prescribed triangles. -/
theorem HubPlan.gate_change (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (J : P.Gate T own a b e (projectAt G e))
    (ref : P.Labels T e x.1 B) (room : P.Room T e X) (labels : P.Labels T e X D) :
    ParitySites.project (projectAt G e) D ∈ J.S ∧
      P.quoted T own a b e X - P.quoted T own a b e x.1 ≤
        J.F (ParitySites.project (projectAt G e) D) - J.F (ParitySites.project (projectAt G e) B) := by
  obtain ⟨mem,le⟩ := R.gate_lower l ev he J room labels
  exact ⟨mem,sub_le_sub le (R.gate_equal l ev hx px he J ref).2.le⟩

end TriangleFree.Forest.Model

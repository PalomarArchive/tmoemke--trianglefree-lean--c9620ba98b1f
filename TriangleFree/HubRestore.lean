-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ArgumentPeel
public import TriangleFree.HubTheorem

@[expose] public section

/-! A leaf spoke belongs to one prescribed page. Its tree edge is absent
in an exterior solution, so restoring the spoke preserves feasibility. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b w u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K : G.Page} {x : Word m × β}

theorem HubPlan.private_spoke (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (he : e ∈ P.treeEdges T) (out : w ∉ T) :
    ∀ L ∈ P.T, g ∈ L.val → L = K := by
  intro L hl gl
  by_contra ne
  have shared : P.Shared g := ⟨L,hl,K,hk,ne,gl,H.turn.mem⟩
  apply out
  rcases R.classify l ev H hk he with ⟨_,old⟩|⟨hf,_⟩|⟨hg,_⟩
  · have hu := ((link_treeEdges H.E (mem_treeEdges.mp old).1).mp old).1
    exact R.sub (R.core.closed _ _ _ H.H.symm shared hu)
  · exact ((link_treeEdges H.F (mem_treeEdges.mp hf).1).mp hf).1
  · exact ((link_treeEdges H.H (mem_treeEdges.mp hg).1).mp hg).1

theorem Exterior.put_outside (ex : P.Exterior T x) (h : G.Links g w u) (out : w ∉ T) :
    P.Exterior T (put x.1 g true,x.2) := by
  have away {i j : Fin n} {k : Fin m} (link : G.Links k i j) (hi : i ∈ T) (hj : j ∈ T) :
      k ≠ g := by
    rintro rfl
    rcases h.cases_ends link with ⟨eq,_⟩|⟨eq,_⟩
    · exact out (eq.symm ▸ hi)
    · exact out (eq.symm ▸ hj)
  constructor
  · intro k hk
    obtain ⟨_,hi,hj⟩ := mem_treeEdges.mp hk
    exact (put_of_ne (away (G.links_edge k) hi hj) x.1 true).trans (ex.1 k hk)
  · intro i j k hi hj hk z r s L H hl gr gs
    exact (put_of_ne (away H.E hi hj) x.1 true).trans (ex.2 i j k hi hj hk z r s L H hl gr gs)

theorem HubPlan.restore_spoke (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (he : e ∈ P.treeEdges T) (out : w ∉ T)
    (r : Vec n) (hx : P.Valid (r + slot w + slot u) x) (ex : P.Exterior T x)
    (miss : x.1 g = false) :
    P.Valid r (put x.1 g true,x.2) ∧ P.Exterior T (put x.1 g true,x.2) ∧
      P.pay (put x.1 g true,x.2) = P.pay x + P.w g := by
  have safe : G.Avoids P.T (put x.1 g true) := by
    intro L hl full
    obtain ⟨_,_,_,_,_,eq,_⟩ := H.H.at_put L (hx.1 L hl) full
    obtain rfl := R.private_spoke l ev H hk he out L hl (by simp [eq])
    have sel := full e H.mem
    rw [put_of_ne (H.E.apart H.H.symm H.F.ne.symm),ex.1 e he] at sel
    contradiction
  rw [add_assoc] at hx
  obtain ⟨valid,pay⟩ := P.place H.H hx miss safe
  exact ⟨valid,ex.put_outside H.H out,pay⟩

end TriangleFree.Forest.Model

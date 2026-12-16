-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestSlots

@[expose] public section

/-! Local replacement on a graph with arbitrary old occupancy. The only
required upper bound concerns the unrelaxed objective. Reproduction checks
just the removed prohibitions. In particular it need not assume any gain
bounds or optimality of the input. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m d : ℕ} {G : Graph n m} {H : Graph n d}
  {β γ : Type} [Fintype β] [Fintype γ]

structure Replacement (P : Model G β) (Q : Model H γ) where
  edge : Fin d → Fin m
  page : H.Page → G.Page
  retained : ∀ L ∈ Q.T, page L ∈ P.T
  distinct : ∀ L ∈ Q.T, ∀ K ∈ Q.T, page L = page K → L = K
  edges : ∀ L ∈ Q.T, (page L).val = L.val.image edge
  represent : ∀ x : Word m × β, G.Admits x.1 P.O x.2 0 →
    (∀ K ∈ P.T, (∀ L ∈ Q.T, page L ≠ K) → ¬∀ e ∈ K.val, x.1 e = true) →
    ∃ c : γ, (∀ v, H.degree (x.1 ∘ edge) v + Q.O.load c v =
      G.degree x.1 v + P.O.load x.2 v) ∧ P.pay x ≤ Q.pay (x.1 ∘ edge,c)
  bound : ∀ y, Q.Valid 0 y → Q.pay y ≤ P.opt 0

def EdgeRich (P : Model G β) : Prop :=
  ∀ e, ∃ x, P.Valid 0 x ∧ P.pay x = P.opt 0 ∧ x.1 e = true

structure Ready (P : Model G β) : Prop where
  strict : P.Indispensable
  slack : P.Slack
  rich : P.EdgeRich

namespace Replacement
variable {P : Model G β} {Q : Model H γ} (B : Replacement P Q)
  {x : Word m × β} {r : Vec n}

omit [Fintype γ] in
theorem avoids {L : H.Page} (hL : L ∈ Q.T)
    (hx : ¬∀ e ∈ (B.page L).val, x.1 e = true) :
    ¬∀ e ∈ L.val, (x.1 ∘ B.edge) e = true := by
  intro sel
  apply hx
  intro e he
  rw [B.edges L hL] at he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  exact sel f hf

omit [Fintype γ] in
theorem transfer (hx : P.Valid r x) (hr : ∀ v, 0 ≤ r v) :
    ∃ y, Q.Valid r y ∧ P.pay x ≤ Q.pay y ∧ y.1 = x.1 ∘ B.edge := by
  obtain ⟨c,hc,p⟩ := B.represent x (P.feasible_down hx hr).2 (fun K hk _ => hx.1 K hk)
  refine ⟨(_,c),⟨?_,?_⟩,p,rfl⟩
  · intro L hl
    exact B.avoids (x := x) hl (hx.1 _ (B.retained L hl))
  · intro v
    simpa only [hc] using (show H.degree (x.1 ∘ B.edge) v + Q.O.load c v + r v ≤ 2 by
      rw [hc]; exact hx.2 v)

omit [Fintype γ] in
theorem puncture {K : H.Page} (hk : K ∈ Q.T) (hx : (P.relax (B.page K)).Valid 0 x) :
    ∃ y, (Q.relax K).Valid 0 y ∧ P.pay x ≤ Q.pay y ∧ y.1 = x.1 ∘ B.edge := by
  obtain ⟨c,hc,p⟩ := B.represent x hx.2
    (fun L hl gone => hx.1 L (Finset.mem_erase.mpr ⟨(gone K hk).symm,hl⟩))
  refine ⟨(_,c),⟨?_,?_⟩,p,rfl⟩
  · intro L hl
    obtain ⟨ne,inT⟩ := Finset.mem_erase.mp hl
    have ne' : B.page L ≠ B.page K := fun eq => ne (B.distinct L inT K hk eq)
    exact B.avoids (x := x) inT
      (hx.1 _ (Finset.mem_erase.mpr ⟨ne',B.retained L inT⟩))
  · intro v
    change H.degree (x.1 ∘ B.edge) v + Q.O.load c v + 0 ≤ 2
    rw [hc]
    exact hx.2 v

include B

theorem optimal : Q.opt 0 = P.opt 0 := by
  obtain ⟨x,hx,px⟩ := P.opt_exists 0 (fun _ => by simp)
  obtain ⟨y,hy,py⟩ := Q.opt_exists 0 (fun _ => by simp)
  obtain ⟨a,ha,pa,_⟩ := B.transfer hx (fun _ => le_rfl)
  exact le_antisymm (py ▸ B.bound y hy) (px ▸ pa.trans (Q.pay_le ha))

theorem gain_le {K : H.Page} (hk : K ∈ Q.T) : P.gain (B.page K) ≤ Q.gain K := by
  obtain ⟨x,hx,px⟩ := (P.relax (B.page K)).opt_exists 0 (fun _ => by simp)
  obtain ⟨y,hy,py,_⟩ := B.puncture hk hx
  unfold gain
  rw [B.optimal,← px]
  exact sub_le_sub (py.trans ((Q.relax K).pay_le hy)) le_rfl

theorem preserve (hx : P.Valid r x) (hr : ∀ v, 0 ≤ r v) (px : P.pay x = P.opt 0) :
    ∃ y, Q.Valid r y ∧ Q.pay y = Q.opt 0 ∧ y.1 = x.1 ∘ B.edge := by
  obtain ⟨y,hy,py,eq⟩ := B.transfer hx hr
  rw [B.optimal]
  exact ⟨y,hy,le_antisymm (B.bound y (Q.feasible_down hy hr)) (px ▸ py),eq⟩

theorem ready (h : P.Ready) : Q.Ready := by
  constructor
  · intro K hk
    exact (h.strict _ (B.retained _ hk)).trans_le (B.gain_le hk)
  · intro v
    obtain ⟨x,hx,px⟩ := h.slack v
    obtain ⟨y,hy,py,_⟩ := B.preserve hx (slot_nonneg v) px
    exact ⟨y,hy,py⟩
  · intro e
    obtain ⟨x,hx,px,he⟩ := h.rich (B.edge e)
    obtain ⟨y,hy,py,eq⟩ := B.preserve hx (fun _ => le_rfl) px
    exact ⟨y,hy,py,by rw [eq]; exact he⟩

end Replacement

theorem ready_graph {w : Vec m} {M : Word m} (hw : Best G.family w M) (hc : G.Covered M w) :
    ∃ T : Finset G.Page, (Model.mk (vacuous n) T w).Ready ∧
      (Model.mk (vacuous n) T w).opt 0 = value w M ∧
      ∀ X ∈ ties G.family M w, (Model.mk (vacuous n) T w).Valid 0 (X,()) := by
  obtain ⟨T,eq,hi,h⟩ := minimize_graph hw
  refine ⟨T,⟨hi,slack_of_covered hc h,?_⟩,eq,fun X hx => (h X hx).1⟩
  intro e
  obtain ⟨X,hx,hxe⟩ := hc.1 e
  exact ⟨_,(h X hx).1,(h X hx).2,hxe⟩

end TriangleFree.Forest.Model

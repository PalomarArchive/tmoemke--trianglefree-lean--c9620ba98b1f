-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustTransfer
public import TriangleFree.AdjustLoss

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v x y : Fin n} {U : Finset (Fin n)}
    {d e f g h i j : Fin m} {K L : G.Page}

/-- Transfer the loss of a page incident to a to the model with b deleted. -/
theorem first_transfer (J : Frame L x a v e f i) (l : P.Laws) (ev : P.EvenExchange)
    (hl : L ∈ P.T) (ba : G.Links d b a) (strong : P.Strong d)
    (pos : 0 < P.rebate a b) (av : P.Eligible e) (bv : b ≠ v) (bx : b ≠ x) :
    P.loss {b,x,a,v} ≤ P.loss {x,a,v} + P.z b - P.rebate a b := by
  have adj : P.Adj a v := ⟨e,J.E,av⟩
  have root : P.Adj b a := ⟨d,ba,P.strong_eligible strong⟩
  have left := l.first_loss ev root adj bv
  have hb : b ∉ ({a,v} : Finset _) := by simp [ba.ne,bv]
  have hx : x ∉ ({a,v} : Finset _) := by simp [J.H.ne,J.F.ne]
  by_cases gi : P.Eligible i
  · have t := (adj.tree_pair l).attach l (mem_insert_self _ _) root
    have eq := t.join_tip l ev adj (by simp) ⟨i,J.H,gi⟩ (by simp [bx.symm,J.H.ne,J.F.ne]) J.F.ne
    rw [insert_comm x b] at eq
    linarith only [eq,left]
  have par := l.outward ba strong pos adj bv
  have high := detour_high (U := {a,v}) J l hl ba strong par gi le_rfl left (by simp)
  have cost := P.rho_eq J.E av
  rw [(l.prices par J.E).2.1] at cost
  have path : ∀ z, P.Valid (del {a,v} + slot b + slot x) z →
      P.pay z + (P.w d + (P.loss {a,v} - P.z a) + P.w f) ≤ P.opt 0 := by
    intro z hz
    linarith only [P.path_bound J.E ba.symm J.F.symm bv.symm J.H.ne.symm bx hz,cost]
  linarith only [l.join_deletions hb hx bx _ path high,left]

theorem second_transfer (H : Frame K a u v e h g) (J : Frame L x u v e f i)
    (l : P.Laws) (ev : P.EvenExchange) (hk : K ∈ P.T) (hl : L ∈ P.T)
    (ba : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (ag : P.Eligible g) (good : P.Eligible e) (bu : b ≠ u) (bv : b ≠ v)
    (bx : b ≠ x) (ax : a ≠ x) :
    P.loss {b,a,x,u,v} ≤ P.loss {a,u,v} + P.loss {x,u,v} - P.loss {u,v} +
      P.z b - P.rebate a b := by
  have au : P.Adj a u := ⟨g,H.H,ag⟩
  have uv : P.Adj u v := ⟨e,J.E,good⟩
  have root : P.Adj b a := ⟨d,ba,P.strong_eligible strong⟩
  have left := l.second_loss ev root au uv bu bv H.F.ne
  have hb : b ∉ ({a,u,v} : Finset _) := by simp [ba.ne,bu,bv]
  have hx : x ∉ ({a,u,v} : Finset _) := by simp [ax.symm,J.H.ne,J.F.ne]
  have t := (uv.tree_pair l).attach l (mem_insert_self _ _) au
  by_cases gi : P.Eligible i
  · have tb := t.attach l (mem_insert_self _ _) root
    have eq := tb.join_tip l ev uv (by simp) ⟨i,J.H,gi⟩ (by simp [bx.symm,ax.symm,J.H.ne,J.F.ne]) J.F.ne
    rw [insert_comm x b,insert_comm x a] at eq
    linarith only [eq,left]
  have par := l.outward ba strong pos au bu
  have par' := par.next l uv H.F.ne
  have right := P.two_tips l H J hk hl ax
  rw [insert_comm a x] at right
  have high := detour_high (U := {a,u,v}) J l hl ba strong par' gi
    (l.increase par).le left right
  have one := P.rho_eq H.H ag
  rw [(l.prices par H.H).2.1] at one
  have two := P.rho_eq H.E good
  rw [(l.prices par' H.E).2.1] at two
  have eq := (uv.tree_pair l).attach_loss l ev (mem_insert_self _ _) au
    (by simp [H.H.ne,H.F.ne])
  unfold fee rebate at eq
  have path : ∀ z, P.Valid (del {a,u,v} + slot b + slot x) z →
      P.pay z + (P.w d + (P.loss {a,u,v} - P.z a) + P.w f) ≤ P.opt 0 := by
    intro z hz
    linarith only [P.long_path ba H.H H.E J.F.symm bu bv bx H.F.ne ax J.H.ne.symm hz,
      one,two,eq]
  have joined := l.join_deletions hb hx bx _ path high
  rw [insert_comm x a] at joined right
  linarith only [joined,left,right]

end TriangleFree.Forest.Model

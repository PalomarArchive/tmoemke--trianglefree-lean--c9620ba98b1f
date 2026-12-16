-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestReach
public import TriangleFree.ForestRouteLoss

@[expose] public section

/-! A positive-gain page cannot contain a long chord of the forest.
Closing a path of at least three edges gives a permitted cycle. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v : Fin n} {U : Finset (Fin n)} {W B L : ℚ}
    {e f : Fin m} {K : G.Page}

theorem rho_gain (l : P.Laws) (h : G.Links e i j) (hk : K ∈ P.T) (he : e ∈ K.val) :
    P.rho i j + P.gain K ≤ P.w e := by
  obtain ⟨x,hx,px,sel⟩ := P.gain_witness (l.pages K hk)
  obtain ⟨hy,py⟩ := (P.relax K).remove h hx (sel e he)
  rw [zero_add] at hy
  have valid : P.Valid (slot i + slot j) (put x.1 e false,x.2) := by
    refine ⟨?_,hy.2⟩
    intro L hL all
    by_cases ne : L = K
    · subst L
      have := all e he
      simp at this
    · exact hy.1 L (Finset.mem_erase.mpr ⟨ne,hL⟩) all
  change P.pay (put x.1 e false,x.2) = P.pay x - P.w e at py
  unfold rho
  linarith [P.pay_le valid]

theorem Route.close (t : P.Route k j U W B L) (hi : i ∉ U)
    (h : G.Links e i j) (g : G.Links f i k) (ne : k ≠ j) (far : ¬ P.Adj k j) :
    P.w e + P.w f + W ≤ P.loss (insert i U) := by
  obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le (insert i U))
  have hi' := P.deleted hx (i := i) (by simp [del])
  have hk := P.deleted hx (i := k) (by simp [del,t.first])
  let s := del U - (slot k + slot j)
  have heq : 0 + del U = s + (slot k + slot j) := by simp [s]
  have eq : del (insert i U) = s + (slot k + slot i) + (slot i + slot j) := by
    rw [del_insert_slot hi, ← zero_add (del U),heq]
    ac_rfl
  rw [eq] at hx
  obtain ⟨hy,py⟩ := P.place h hx (h.absent hi') (hx.1.put_free h hi')
  have hk' : G.degree (put x.1 e true) k ≤ 0 := by
    rw [h.degree_away _ g.ne.symm ne]
    exact hk
  obtain ⟨hz,pz⟩ := P.place g.symm hy (g.symm.absent hk') (hy.1.put_free g.symm hk')
  have st := Only.starts hk' g.symm
  obtain ⟨a,ha,pa⟩ := t.insert_path (r := 0) hz (fun _ => le_rfl) heq
    (fun _ u => st.absent u h.ne.symm) (fun u => (far (t.pair_adj ne u)).elim)
  unfold loss
  linarith [P.pay_le ha]

def Near (P : Model G β) (i j : Fin n) : Prop :=
  P.Adj i j ∨ ∃ k, P.Adj i k ∧ P.Adj k j

theorem Laws.near (l : P.Laws) (h : G.Links e i j) (hk : K ∈ P.T) (he : e ∈ K.val)
    (conn : Relation.EqvGen P.Adj i j) : P.Near i j := by
  obtain ⟨_,_,_,_,p⟩ := reach_of_connected conn
  have upper := (p.exact_loss l).2.1
  cases p with
  | point => exact (h.ne rfl).elim
  | @step i k j U W B L f g gt hi t =>
    by_cases ne : k = j
    · subst k
      exact .inl ⟨f,g,gt⟩
    by_cases step : P.Adj k j
    · exact .inr ⟨k,⟨f,g,gt⟩,step⟩
    have le := t.close hi h g ne step
    linarith [rho_gain l h hk he,l.pages K hk]

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PagePath
public import TriangleFree.ForestInsert

@[expose] public section

/-! The two-page inequality. After erasing the triangles, the split
outcome of exchange would restore both paths at a strict profit. The other
outcome can pay for a square and a solution deleting the hubs. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β) [Fintype β]
    {u v a b : Fin n} {e f g i j : Fin m} {K L : G.Page}

theorem strip_gain (hk : 0 < P.gain K) (he : G.Links e u v)
    (hf : G.Links f u a) (hg : G.Links g v a) (eq : K.val = {e,f,g}) :
    ∃ x, P.Valid (del {a,u,v}) x ∧
      P.pay x + P.w e + P.w f + P.w g = P.opt 0 + P.gain K := by
  obtain ⟨x,hx,heq,sel⟩ := P.gain_witness hk
  rw [eq] at sel
  obtain ⟨y,py⟩ := (P.relax K).remove he hx (sel e (by simp))
  have y' : P.Valid (0 + (slot u + slot v)) (put x.1 e false,x.2) := by
    refine ⟨?_,y.2⟩
    intro L hl
    by_cases h : L = K
    · subst L
      intro all
      have := all e (by simp [eq])
      simp at this
    · exact y.1 L (Finset.mem_erase.mpr ⟨h,hl⟩)
  change P.pay (put x.1 e false,x.2) = P.pay x - P.w e at py
  obtain ⟨z,pz⟩ := P.remove hf y' (by
    simp only [put_of_ne (hf.apart he hg.ne.symm)]
    exact sel f (by simp))
  obtain ⟨t,pt⟩ := P.remove hg z (by
    simp only [put_of_ne (hg.symm.apart hf.symm he.ne.symm), put_of_ne (hg.apart he.symm hf.ne.symm)]
    exact sel g (by simp))
  have hs : del {a,u,v} =
      0 + (slot u + slot v) + (slot u + slot a) + (slot v + slot a) := by
    rw [del_insert_slot (by simp [hf.ne.symm,hg.ne.symm]),
      del_insert_slot (by simpa using he.ne),del_single,zero_add]
    ac_rfl
  rw [hs]
  exact ⟨_,t,by rw [pt,pz,py,heq]; ring⟩

theorem path_bound (he : G.Links e u v) (hf : G.Links f u a)
    (hg : G.Links g v b) (hva : v ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    {x : Word m × β} (hx : P.Valid (del {u,v} + slot a + slot b) x) :
    P.pay x + P.w f + P.w g + P.w e ≤ P.opt 0 := by
  have hu := P.deleted hx (i := u) (by simp [slot,del,hf.ne,hub])
  have hv := P.deleted hx (i := v) (by simp [slot,del,hva,hg.ne])
  rw [← zero_add (del {u,v})] at hx
  obtain ⟨h,p⟩ := P.path he hf hg hva hub hab hx hu hv
  rw [← p]
  exact P.pay_le h

theorem shared (hex : P.Exchange) (hs : P.Indispensable)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (hne : K ≠ L) (hek : e ∈ K.val) (hel : e ∈ L.val) :
    P.gain K + P.gain L ≤ P.q e := by
  have he := G.links_edge e
  obtain ⟨a,f,g,hf,hg,hk'⟩ := he.spokes K hek
  obtain ⟨b,i,j,hi,hj,hl'⟩ := he.spokes L hel
  have hab : a ≠ b := by
    rintro rfl
    rw [hi.unique hf,hj.unique hg] at hl'
    exact hne (Subtype.ext (hk'.trans hl'.symm))
  obtain ⟨x,hx,px⟩ := P.strip_gain (hs K hk) he hf hg hk'
  obtain ⟨y,hy,py⟩ := P.strip_gain (hs L hl) he hi hj hl'
  rcases hex.two (by simp [hf.ne.symm,hg.ne.symm]) (by simp [hi.ne.symm,hj.ne.symm])
    hab hx hy with ⟨s,t,hs',ht',pay,_⟩ | ⟨s,t,hs',ht',pay,_⟩
  · have eq : insert a (insert b ({(G.edge e).1,(G.edge e).2} : Finset (Fin n))) =
        {a,(G.edge e).1,(G.edge e).2,b} := by
      rw [Finset.insert_comm b, Finset.pair_comm b]
    rw [eq] at hs'
    obtain ⟨z,hz,pz⟩ := P.square hf.symm hg.symm hi hj he.ne hab hs'
    unfold q loss
    linarith [P.pay_le hz,P.pay_le ht']
  · have h₁ := P.path_bound he hf hj hg.ne hi.ne hab hs'
    rw [add_assoc,add_comm (slot a),← add_assoc] at ht'
    have h₂ := P.path_bound he hi hg hj.ne hf.ne hab.symm ht'
    linarith [hs K hk, hs L hl]

theorem shared_strong (hex : P.Exchange) (hs : P.Indispensable)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (hne : K ≠ L) (hek : e ∈ K.val) (hel : e ∈ L.val) :
    P.Strong e := by
  refine ⟨by linarith [P.shared hex hs hk hl hne hek hel,hs K hk,hs L hl],?_⟩
  intro U hu heu
  by_cases eq : U = K
  · subst U
    linarith [P.shared hex hs hk hl hne hek hel, hs L hl]
  · linarith [P.shared hex hs hu hk eq heu hek,hs K hk]

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleLayer

@[expose] public section

/-! A triangle with three distinct tips, one on each edge. -/
namespace TriangleFree.Graph.Visible

open Finset

/-- On the first step outside a set, the shared edge and the old third vertex
are still inside. The new triangle is reachable. -/
theorem fan_escape {α : Type*} [DecidableEq α] [Fintype α] {R : α → α → Prop}
    {A S : Finset α} (ha : A ⊆ S) (bad : ¬ component R A ⊆ S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∉ S,
      x ≠ y ∧ R x y ∧ R x z ∧ R y z ∧ R x w ∧ R y w ∧ Reach R A {x,y,w} := by
  classical
  obtain ⟨v,hv,vo⟩ := not_subset.mp bad
  obtain ⟨B,⟨k,T,t⟩,vb⟩ := (mem_filter.mp hv).2
  by_contra hn
  have stay (i : ℕ) (hi : i ≤ k) : T i ⊆ S := by
    induction i with
    | zero => rwa [t.src]
    | succ i ih =>
      have inside := ih (by omega)
      by_contra ex
      obtain ⟨w,hw,wo⟩ := not_subset.mp ex
      obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp (t.next i hi)
      obtain ⟨xi,xj⟩ := mem_inter.mp hx
      obtain ⟨yi,yj⟩ := mem_inter.mp hy
      have t0 := t.all i (by omega)
      have t1 := t.all (i+1) hi
      obtain ⟨z,hz,hne⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x,y} : Finset α).card < (T i).card by rw [card_pair d,t0.1]; decide)
      simp only [mem_insert,mem_singleton,not_or] at hne
      have xw : x ≠ w := fun e => wo (e ▸ inside xi)
      have yw : y ≠ w := fun e => wo (e ▸ inside yi)
      have he : {x,y,w} = T (i+1) := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨xj,insert_subset_iff.mpr ⟨yj,singleton_subset_iff.mpr hw⟩⟩) (by
          rw [t1.1,card_insert_of_notMem (show x ∉ ({y,w} : Finset α) by simp [d,xw]),
            card_pair yw])
      refine hn ⟨x,inside xi,y,inside yi,z,inside hz,w,wo,d,t0.sub xi yi d,
        t0.sub xi hz (Ne.symm hne.1),t0.sub yi hz (Ne.symm hne.2),t1.sub xj hw xw,t1.sub yj hw yw,?_⟩
      rw [he]
      exact ⟨i+1,T,t.truncate _ hi⟩
  exact vo (stay k le_rfl (t.dst.symm ▸ vb))

/-- The three edges of the central triangle, then the two edges to each tip. -/
def FanPair (i j : Fin 6) : Prop :=
  (i,j) = (0,1) ∨ (i,j) = (1,2) ∨ (i,j) = (0,2) ∨
  (i,j) = (0,3) ∨ (i,j) = (1,3) ∨ (i,j) = (1,4) ∨
  (i,j) = (2,4) ∨ (i,j) = (0,5) ∨ (i,j) = (2,5)

private theorem fan_four {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (small : Small R) {x a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ra : R x a) (rb : R x b) (rc : R x c) (rd : R x d)
    (w : α) (rw : R x w) : w = a ∨ w = b ∨ w = c ∨ w = d := by
  let s : Finset α := {a,b,c,d}
  have bound := small x (insert w s) (by
    intro z hz
    simp only [s,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption)
  have size : s.card = 4 := by simp [s,hab,hac,had,hbc,hbd,hcd]
  suffices w ∈ s by simpa [s] using this
  by_contra hw
  rw [card_insert_of_notMem hw,size] at bound
  omega

/-- All neighbours of the centre are in the six-vertex set. If a reachable
triangle leaves this set, two tips support the new vertex and use their last
available edges. Only one tip remains, too little for a second exit. -/
private theorem fan_closure {α : Type*} [DecidableEq α] [Fintype α] {R : α → α → Prop}
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x) (small : Small R)
    {A S : Finset α} (ha : A ⊆ S) (ac : A.card = 3) (sc : S.card = 6)
    (hc : ∀ x ∈ A, ∀ v, R x v → v ∈ S)
    (ht : ∀ x ∈ S, x ∉ A → ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ R x i ∧ R x j) :
    (component R A).card ≤ 7 := by
  by_cases sub : component R A ⊆ S
  · exact (card_le_card sub).trans (by omega)
  obtain ⟨x,hx,y,hy,_,_,w,wo,d,xy,_,_,xw,yw,_⟩ := fan_escape ha sub
  have xn : x ∉ A := fun h => wo (hc x h w xw)
  have yn : y ∉ A := fun h => wo (hc y h w yw)
  have wn : w ∉ A := fun h => wo (ha h)
  let F := insert x (insert y A)
  have fs : F ⊆ S := insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,ha⟩⟩
  have fc : F.card = 5 := by simp [F,d,xn,yn,ac]
  -- The only neighbour outside F allowed to either of the two tips is w.
  have tip (u v : α) (hu : u ∈ S) (vn : v ∉ A) (vf : v ∈ F)
      (uv : R u v) (uw : R u w) (un : u ∉ A) :
      ∀ z, R u z → z ∉ F → z = w := by
    obtain ⟨i,hi,j,hj,dij,ui,uj⟩ := ht u hu un
    have vw : v ≠ w := fun e => wo (e ▸ fs vf)
    intro z uz zo
    rcases fan_four (c := v) (d := w) small dij (fun e => vn (e ▸ hi)) (fun e => wn (e ▸ hi))
        (fun e => vn (e ▸ hj)) (fun e => wn (e ▸ hj)) vw ui uj uv uw z uz with
      rfl|rfl|rfl|rfl
    · exact (zo (mem_insert_of_mem (mem_insert_of_mem hi))).elim
    · exact (zo (mem_insert_of_mem (mem_insert_of_mem hj))).elim
    · exact (zo vf).elim
    · rfl
  have only (u : α) (uf : u ∈ F) (z : α) (uz : R u z) (zo : z ∉ F) :
      z = w ∨ (u ∈ A ∧ z ∈ S) := by
    simp only [F,mem_insert] at uf
    rcases uf with rfl|rfl|ua
    · exact .inl (tip _ y hx yn (by simp [F]) xy xw xn z uz zo)
    · exact .inl (tip _ x hy xn (by simp [F]) (sym _ _ xy) yw yn z uz zo)
    · exact .inr ⟨ua,hc _ ua _ uz⟩
  suffices component R A ⊆ insert w S from
    (card_le_card this).trans (by rw [card_insert_of_notMem wo,sc])
  by_contra bad
  obtain ⟨a,ha',b,hb',c,hc',v,vo,ab,_,avc,bvc,av,bv,_⟩ :=
    fan_escape (ha.trans (subset_insert w S)) bad
  have free (u : α) (uv : R u v) : u ∉ F := by
    intro uf
    rcases only _ uf _ uv (fun vf => vo (mem_insert_of_mem (fs vf))) with e|⟨_,vs⟩
    · exact vo (mem_insert.mpr (.inl e))
    · exact vo (mem_insert_of_mem vs)
  -- The second exit would have to use w and the last tip as its shared edge.
  have rest : {a,b} = insert w S \ F := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨ha',free _ av⟩,
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hb',free _ bv⟩)⟩
    · rw [card_sdiff_of_subset (fs.trans (subset_insert w S)),
        card_insert_of_notMem wo,sc,fc,card_pair ab]
  have cf : c ∈ F := by
    by_contra co
    have cm : c ∈ ({a,b} : Finset α) := rest.symm ▸ mem_sdiff.mpr ⟨hc',co⟩
    rcases mem_insert.mp cm with rfl|e
    · exact irr _ avc
    · exact irr _ ((mem_singleton.mp e) ▸ bvc)
  have cw : R c w := by
    have wm : w ∈ ({a,b} : Finset α) := by
      rw [rest]
      exact mem_sdiff.mpr ⟨mem_insert_self _ _,fun h => wo (fs h)⟩
    rcases mem_insert.mp wm with e|e
    · rw [e]; exact sym _ _ avc
    · rw [mem_singleton] at e
      rw [e]; exact sym _ _ bvc
  have cn : c ∉ A := fun ca => wo (hc _ ca _ cw)
  have aw := (only _ cf _ (sym _ _ avc) (free _ av)).resolve_right (fun h => cn h.1)
  have bw := (only _ cf _ (sym _ _ bvc) (free _ bv)).resolve_right (fun h => cn h.1)
  exact ab (aw.trans bw.symm)

/-- If every side of a triangle supports a different external vertex, the
entire edge-sharing component has at most seven vertices. -/
theorem fan_bound {α : Type*} [DecidableEq α] [Fintype α] {R : α → α → Prop}
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x) (small : Small R)
    {A : Finset α} (p : Fin 6 → α) (inj : Function.Injective p)
    (ad : ∀ i j : Fin 6, FanPair i j → R (p i) (p j)) (ha : A = {p 0,p 1,p 2}) :
    (component R A).card ≤ 7 := by
  let S := univ.image p
  have hp (i) : p i ∈ S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have full (u a b c d : Fin 6)
      (dis : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      (ra : R (p u) (p a)) (rb : R (p u) (p b)) (rc : R (p u) (p c))
      (rd : R (p u) (p d)) : ∀ v, R (p u) v → v ∈ S := by
    obtain ⟨ab,ac,ad',bc,bd,cd⟩ := dis
    intro v rv
    rcases fan_four small (inj.ne ab) (inj.ne ac) (inj.ne ad') (inj.ne bc) (inj.ne bd)
        (inj.ne cd) ra rb rc rd v rv with rfl|rfl|rfl|rfl <;> apply hp
  have e01 := ad 0 1 (by simp [FanPair])
  have e12 := ad 1 2 (by simp [FanPair])
  have e02 := ad 0 2 (by simp [FanPair])
  have e03 := ad 0 3 (by simp [FanPair])
  have e13 := ad 1 3 (by simp [FanPair])
  have e14 := ad 1 4 (by simp [FanPair])
  have e24 := ad 2 4 (by simp [FanPair])
  have e05 := ad 0 5 (by simp [FanPair])
  have e25 := ad 2 5 (by simp [FanPair])
  subst A
  refine fan_closure sym irr small (S := S) ?_ ?_ ?_ ?_ ?_
  · exact insert_subset_iff.mpr ⟨hp 0,insert_subset_iff.mpr ⟨hp 1,singleton_subset_iff.mpr (hp 2)⟩⟩
  · simp [inj.eq_iff]
  · simp [S,card_image_of_injective _ inj]
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact full 0 1 2 3 5 (by decide) e01 e02 e03 e05
    · exact full 1 0 2 3 4 (by decide) (sym _ _ e01) e12 e13 e14
    · exact full 2 0 1 4 5 (by decide) (sym _ _ e02) (sym _ _ e12) e24 e25
  · intro x hx h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp only [mem_insert,mem_singleton,inj.eq_iff,not_or] at h
    rcases (show i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl|rfl|rfl
    · exact ⟨p 0,by simp,p 1,by simp,inj.ne (by decide),sym _ _ e03,sym _ _ e13⟩
    · exact ⟨p 1,by simp,p 2,by simp,inj.ne (by decide),sym _ _ e14,sym _ _ e24⟩
    · exact ⟨p 0,by simp,p 2,by simp,inj.ne (by decide),sym _ _ e05,sym _ _ e25⟩

end TriangleFree.Graph.Visible

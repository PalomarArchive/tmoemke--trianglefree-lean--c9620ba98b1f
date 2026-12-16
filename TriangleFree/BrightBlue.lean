-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightRed

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
include R l ev he hx px

/-- At a missing tree edge with an old chord, the old complete
tips already account for every visible leaf once the edge is blue. -/
theorem HubPlan.bright_blue_tips (off : x.1 e = false) (on : N e = true)
    (small : (P.litPages x.1 N e).card ≤ 2) (pos : (P.routed T x.1 e).Nonempty) :
    P.fullTips T e (tint x.1 N) ⊆ P.fullTips T e x.1 := by
  let A := P.routed T x.1 e
  let B := P.fullTips T e x.1
  let U := P.litPages x.1 N e
  have live : tint x.1 N e = true := Bool.or_eq_true_iff.mpr (.inr on)
  have old : A ⊆ U := by
    intro K hk
    obtain ⟨sel,mem⟩ := mem_routed.mp hk
    refine mem_litPages.mpr ⟨(mem_chords.mp sel).1,mem,?_⟩
    intro i hi
    cases z : x.1 i
    · rw [R.routed_missing l ev hx px off hk _ hi z]
      exact live
    exact Bool.or_eq_true_iff.mpr (.inl z)
  have sub : A ∪ B ⊆ U :=
    union_subset old ((tips_mono (fun _ z => Bool.or_eq_true_iff.mpr (.inl z))).trans
      (tips_lit live))
  have all : U ⊆ A ∪ B := by
    obtain ⟨K,hk⟩ := pos
    by_cases sh : P.Shared e
    · obtain ⟨same,nil|⟨two,_⟩⟩ := R.absent_shared l ev hx px he off sh
      · exact (notMem_empty K (nil ▸ mem_union_left _ hk)).elim
      have count : (A ∪ B).card = 2 := by
        unfold A B fullTips
        rw [← same,inter_self]
        exact two
      exact (eq_of_subset_of_card_le sub (small.trans count.ge)).ge
    intro L hl
    obtain ⟨lk,le',_⟩ := mem_litPages.mp hl
    obtain ⟨kk,ke,_⟩ := mem_litPages.mp (old hk)
    have eq : L = K := by_contra fun ne => sh ⟨L,lk,K,kk,ne,le',ke⟩
    exact mem_union_left _ (eq.symm ▸ hk)
  intro K hk
  exact (mem_union.mp (all (tips_lit live hk))).resolve_left fun ha =>
    disjoint_left.mp (P.tips_disjoint T (tint x.1 N) x.1 e) (mem_routed.mp ha).1 hk

/-- Both one- and two-chord blue books use the same type of fixed
linear credit. Even a common chord needs no special numeric case. -/
theorem HubPlan.bright_blue (off : x.1 e = false) (on : N e = true)
    (small : (P.litPages x.1 N e).card ≤ 2) (pos : (P.routed T x.1 e).Nonempty)
    (avoid : P.AvoidBundle T N) {test : Word m → Prop}
    (sub : ∀ X, test X → ∀ i, X i = true → tint x.1 N i = true)
    (back : ∀ X, test X → P.Backed T e X) :
    P.Offer T a b e x.1 N 0 test := by
  have old := R.bright_blue_tips l ev he hx px off on small pos
  have live : tint N x.1 e = true := Bool.or_eq_true_iff.mpr (.inl on)
  obtain ⟨s,h⟩ := avoid.pivots he on live
  have pins (K) (hk : K ∈ P.fullTips T e x.1) :=
    h K (tips_mono (fun _ z => Bool.or_eq_true_iff.mpr (.inr z)) hk)
  refine R.offer_blue l ev he hx px (s := s) off on pos
    (fun K hk => (pins K hk).2.2.2) (fun K hk => (pins K hk).2.2.1) back ?_
  exact fun X q => tips_cover (fun K hk => ⟨(pins K hk).1,(pins K hk).2.1⟩)
    ((tips_mono (sub X q)).trans old)

end TriangleFree.Forest.Model

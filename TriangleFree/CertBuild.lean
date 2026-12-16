-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.UpperBound

@[expose] public section

/-!
Static compression. The certificate is evaluated at the frozen prices,
so regularity transfers directly and needs no maximizer at the live prices.
Fee preservation only uses the layout and the retained prices.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {L : Layout (Port n m)} {S D : Domain n m}
    {G K : Table n m ℝ} {H : Family n m} {p q : Port n m → ℝ}
    {A : Assignment n m} {c : Port n m → Bool}

namespace Stored
variable (B : Stored W D K L S G H) (T : L.Round k)

theorem compress_certified (pos : 0 < k) (gate : T.AtGates)
    (across : T.Across (directions A c)) (last : T.Last (directions A c))
    (cert : T.Certified A S (shift G (p-q)) c)
    (funds : T.Retains pos p q) (F : B.Payment (p-q)) :
    ∃ B' : Stored W D K (T.next pos) (T.dom A S) (T.frozenScore A S G p q)
        (insert (T.newRow B A c) H),
      B'.f = T.mapped A B.f ∧ B'.frame.lab = T.renew B.frame.lab (directions A c) ∧
      B'.π = F.π ∧ (∀ r ∈ H, B'.fee r = F.fee r) ∧
      priced K (insert (T.newRow B A c) H) B'.π B'.fee = priced K H F.π F.fee := by
  let b := directions A c
  obtain ⟨E,labeq⟩ := T.update B.frame b pos gate across last A (fun _ => rfl)
  let r := T.newRow B A c
  have fresh : r ∉ H := T.fresh_new B.frame b pos gate across last
  let fee (s : Row n m) := if s = r then (0 : ℝ) else F.fee s
  have keep (s) (hs : s ∈ H) : fee s = F.fee s :=
    ite_eq_right (fun (e : s = r) => fresh (e ▸ hs))
  have eq : priced K (insert r H) F.π fee = priced K H F.π F.fee := by
    funext v X
    rw [priced,priced,Finset.sum_insert fresh,show fee r = 0 by simp [fee],zero_mul,zero_add]
    congr 1
    exact Finset.sum_congr rfl fun s hs => by rw [keep s hs]
  have reg := T.regular_next pos gate last cert (B.upper funds.old.legal)
  refine ⟨⟨T.mapped A B.f,E,T.preserved_next pos A B.original,?_,F.π,F.anti,
    fee,?_,?_,?_,T.exchange A S _ (shift_exchange B.exchange (p-q)),
    reg⟩,rfl,labeq,rfl,keep,eq⟩
  · intro v
    rw [Layout.Round.dom,B.dom,Finset.image_image]
    rfl
  · intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · simp [fee,h,r]
    rw [keep s h]
    exact F.nonneg s h
  · intro g hg
    rw [labeq]
    rcases (T.mem_next pos).mp hg with h | old
    · rw [h]
      exact ite_eq_left rfl
    have oldg := (T.mem_untouched.mp old).1
    have same : g.image (T.renew B.frame.lab b) = g.image B.frame.lab :=
      Finset.image_congr fun _ ha => T.renew_away B.frame.lab b (T.untouched_away old ha)
    obtain ⟨a,ha⟩ := L.present g oldg
    rw [same,keep _ (B.frame.old g oldg),F.live g oldg a ha,Pi.sub_apply,
      funds.keep a (T.untouched_away old ha)
        (fun m => Finset.disjoint_left.mp (T.fresh_apart old) m ha),sub_self]
  intro v
  rw [eq]
  have localMax := T.fiber A S (shift G (p-q)) v
  rw [B.dom v] at localMax
  exact (F.fiber v).comp localMax

section
variable
    (pos : 0 < k) (gate : T.AtGates)
    (across : T.Across (directions A c)) (last : T.Last (directions A c))
    (funds : T.Retains pos p q) (F : B.Payment (p-q)) (P : B.Payment p)
    (B' : Stored W D K (T.next pos) (T.dom A S) (T.frozenScore A S G p q)
      (insert (T.newRow B A c) H))
    (labeq : B'.frame.lab = T.renew B.frame.lab (directions A c))
    (frozen : ∀ r ∈ H, B'.fee r = F.fee r) (P' : B'.Payment q)

include gate across last funds labeq frozen

theorem same_fees_certified :
    (∀ r ∈ H, P'.fee r = P.fee r) ∧ P'.fee (T.newRow B A c) = 0 := by
  classical
  have fresh : T.newRow B A c ∉ H :=
    T.fresh_new B.frame (directions A c) pos gate across last
  have labels (g) (hg : g ∈ T.untouched) : g.image B'.frame.lab = g.image B.frame.lab := by
    rw [labeq]
    exact Finset.image_congr fun _ ha =>
      T.renew_away _ _ (T.untouched_away hg ha)
  have inserted : T.newRow B A c = T.fresh.image B'.frame.lab := by
    rw [labeq]
    rfl
  constructor
  · intro r hr
    by_cases active : ∃ g ∈ T.untouched, g.image B.frame.lab = r
    · obtain ⟨g,hg,rfl⟩ := active
      have old := (T.mem_untouched.mp hg).1
      obtain ⟨a,ha⟩ := L.present g old
      have live := P'.live g ((T.mem_next pos).mpr (.inr hg)) a ha
      rw [labels g hg] at live
      rw [live,P.live g old a ha]
      exact funds.keep _ (T.untouched_away hg ha) fun h =>
        Finset.disjoint_left.mp (T.fresh_apart hg) h ha
    have inactive (g) (hg : g ∈ (T.next pos).groups) : g.image B'.frame.lab ≠ r := by
      rcases (T.mem_next pos).mp hg with rfl | old
      · rw [← inserted]
        exact fun h => fresh (h.symm ▸ hr)
      rw [labels g old]
      exact fun h => active ⟨g,old,h⟩
    rw [P'.fixed r (Finset.mem_insert_of_mem hr) inactive,frozen r hr]
    by_cases previous : ∃ g ∈ L.groups, g.image B.frame.lab = r
    · obtain ⟨g,hg,rfl⟩ := previous
      have absorbed : ¬∀ i, T.visit i ≠ some g := fun all =>
        active ⟨g,T.mem_untouched.mpr ⟨hg,all⟩,rfl⟩
      obtain ⟨i,hi⟩ := not_forall.mp absorbed
      obtain ⟨_,a,ha,_,_,hl,_⟩ := T.center i g (not_not.mp hi)
      have hidden : ¬ T.away a := fun h =>
        ((T.away_clone ⟨g,hg,ha⟩).mp h i).1 hl.symm
      rw [F.live g hg a ha,P.live g hg a ha,Pi.sub_apply,funds.hidden a hidden,sub_zero]
    have old (g) (hg : g ∈ L.groups) : g.image B.frame.lab ≠ r :=
      fun h => previous ⟨g,hg,h⟩
    rw [F.fixed r hr old,P.fixed r hr old]
  obtain ⟨a,ha⟩ := T.fresh_nonempty pos
  refine (congrArg P'.fee inserted).trans ?_
  rw [P'.live _ ((T.mem_next pos).mpr (.inl rfl)) a ha,funds.fresh _ ha]

end

/-- Without choosing an active search state, freeze the price difference
and preserve every old charge for every choice of payments. -/
theorem contract_certified (pos : 0 < k) (gate : T.AtGates)
    (across : T.Across (directions A c)) (last : T.Last (directions A c))
    (cert : T.Certified A S (shift G (p-q)) c) (funds : T.Retains pos p q) :
    ∃ B' : Stored W D K (T.next pos) (T.dom A S) (T.frozenScore A S G p q)
        (insert (T.newRow B A c) H),
      B'.f = T.mapped A B.f ∧ B'.frame.lab = T.renew B.frame.lab (directions A c) ∧
      (∀ v U, priced K (insert (T.newRow B A c) H) B'.π B'.fee v U =
        priced K H B.π B.fee v U + priceScore (p-q) v (B.f v U)) ∧
      ∀ (P : B.Payment p) (P' : B'.Payment q),
        (∀ r ∈ H, P'.fee r = P.fee r) ∧ P'.fee (T.newRow B A c) = 0 := by
  obtain ⟨F⟩ := B.fund funds.old
  obtain ⟨B',proj,labels,_,frozen,raw⟩ :=
    B.compress_certified T pos gate across last cert funds F
  exact ⟨B',proj,labels,fun v U => (congrFun (congrFun raw v) U).trans (F.full v U),
    fun P P' => B.same_fees_certified T pos gate across last funds F P B' labels frozen P'⟩

end Stored
end TriangleFree.Search

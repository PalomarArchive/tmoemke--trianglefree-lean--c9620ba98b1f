-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnConflict
public import TriangleFree.TurnReplace
public import TriangleFree.TurnTipOnce
public import TriangleFree.TurnTipHits

@[expose] public section

/-! No degree-two tip in a minimal failure. Either the tip itself
provides a turn, or its two hub turns would have to be blocked by
different triangles. The latter saturate both hubs. -/
namespace TriangleFree.Turn
open Finset
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α} {x a b c d : α}

namespace Tip

theorem at_hub (bad : Bad P F) (t : {x,a,b} ∈ F)
    (tip : ∀ y, Edge F x y → y = a ∨ y = b)
    (op : P a x ≠ P a b) {r : Plan α}
    (old : Uses P (F.erase {x,a,b}) r) (done : ∀ B ∈ F.erase {x,a,b}, Hits r B) :
    ∃ c, r a b c ∧ x ≠ c ∧ {a,b,c} ∈ F ∧ P a b ≠ P a c := by
  rw [insert_comm x a] at t old done
  rcases bad.blocked t op old done with ⟨w,h⟩|⟨w,h⟩
  · obtain ⟨ne,g⟩ := mem_erase.mp (old.good _ _ _ h).1
    have e := (bad.toProper.edges g).2.2
    have wa := (bad.toProper.triple g).2.1.symm
    have wb := (tip _ e).resolve_left wa
    exact (ne (by rw [wb])).elim
  · obtain ⟨h',e⟩ := old.good _ _ _ h
    obtain ⟨ne,g⟩ := mem_erase.mp h'
    exact ⟨w,h,by rintro rfl; exact ne (by rw [pair_comm]),g,e⟩

theorem fix_hubs (bad : Bad P F) (t : {x,a,b} ∈ F)
    (tip : ∀ y, Edge F x y → y = a ∨ y = b)
    (oa : P a x ≠ P a b) (ob : P b x ≠ P b a)
    (hc : {a,b,c} ∈ F) (hd : {b,a,d} ∈ F) (g : Distinct x a b c d)
    (oc : P a b ≠ P a c) (od : P b a ≠ P b d) : False := by
  have p := bad.toProper
  obtain ⟨xa,xb,ab⟩ := p.edges t
  obtain ⟨_,ac,bc⟩ := p.edges hc
  obtain ⟨_,bd,ad⟩ := p.edges hd
  have acx := eq_of_ne oa oc.symm
  have bdx := eq_of_ne ob od.symm
  have axd := p.cap a x c d xa.symm ac ad g.xc g.xd g.cd acx
  have bxc := p.cap b x d c xb.symm bd bc g.xd g.xc g.cd.symm bdx
  have abd := eq_of_ne oa.symm axd.symm
  have bac := eq_of_ne ob.symm bxc.symm
  have acd : P a c ≠ P a d := by rw [← acx]; exact axd
  have bcd : P b c ≠ P b d := by rw [← bdx]; exact bxc.symm
  have cab : P c a ≠ P c b := by rw [p.sym c a,p.sym c b,← bac,p.sym b a]; exact oc.symm
  have dab : P d a ≠ P d b := by rw [p.sym d a,p.sym d b,← abd,p.sym a b]; exact od
  have left := only_four p xa.symm ab ac ad g.xc g.bd acx abd oa
  have right := only_four p xb.symm ab.symm bd bc g.xd g.ac bdx bac ob
  apply bad.replace (fun A => a ∉ A ∧ b ∉ A) ⟨_,t,by simp⟩
    (repair x a b c d) (pairs g) (legal oa ob acd bcd cab dab)
  · intro i j k h A _ free hi hj
    rcases hits_hub _ _ _ h with rfl|rfl|rfl|rfl
    · exact free.1 hi
    · exact free.2 hi
    · exact free.1 hj
    · exact free.2 hj
  · intro A h no
    apply all_hits p tip left _ g A h
    · by_cases m : a ∈ A
      · exact .inl m
      · exact .inr (by by_contra q; exact no ⟨m,q⟩)
    · intro y hy
      exact (right y hy).imp_right (fun k => k.imp_right Or.symm)

end Tip

theorem Bad.no_tip (bad : Bad P F) (t : {x,a,b} ∈ F)
    (tip : ∀ y, Edge F x y → y = a ∨ y = b) : False := by
  have p := bad.toProper
  have same : P x a = P x b := by
    by_contra ne
    rcases bad.conflict t ne with ⟨z,zb,h,_⟩|⟨z,za,h,_⟩
    · exact (p.triple h).2.2.symm ((tip _ (p.edges h).2.1).resolve_right zb)
    · exact (p.triple h).2.2.symm ((tip _ (p.edges h).2.1).resolve_left za)
  have f := p.mixed x a b t same
  have oa : P a x ≠ P a b := by rw [p.sym a x]; exact f
  have ob : P b x ≠ P b a := by rw [p.sym b x,p.sym b a,← same]; exact f
  obtain ⟨r,old,done,uniq⟩ := Cover.once p (bad.less _ (erase_ssubset t)) (erase_subset _ _)
  obtain ⟨c,i,xc,hc,oc⟩ := Tip.at_hub bad t tip oa old done
  rw [pair_comm a b] at t old done
  obtain ⟨d,j,xd,hd,od⟩ := Tip.at_hub bad t (fun y e => (tip y e).symm) ob old done
  have cd : c ≠ d := by rintro rfl; exact uniq a b c i j
  obtain ⟨xa,xb,ab⟩ := p.triple (show ({x,a,b} : Finset α) ∈ F by rwa [pair_comm a b])
  obtain ⟨_,ac,bc⟩ := p.triple hc
  obtain ⟨_,bd,ad⟩ := p.triple hd
  rw [pair_comm b a] at t
  exact Tip.fix_hubs bad t tip oa ob hc hd ⟨xa,xb,xc,xd,ab,ac,ad,bc,bd,cd⟩ oc od

end TriangleFree.Turn

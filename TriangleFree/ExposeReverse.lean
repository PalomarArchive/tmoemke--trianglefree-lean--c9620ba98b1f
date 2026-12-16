-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExposeToggle

@[expose] public section

/-!
A reversal in a whole layer. The only possible compensation for the
gain at a zero site would move a selected mark to that site in the
same layer. Such a turn contradicts regularity at its common center.
-/
namespace TriangleFree.ParitySites
variable {m : ℕ} {L : List (ParitySite m)} {s : ParitySite m}
  {S : Finset (Word m)} {F : Word m → ℝ} {q : Prices ℝ m} {X Y : Word m}

noncomputable def paidAt (L : List (ParitySite m)) (F : Word m → ℝ) (q : Prices ℝ m)
    (X : Word m) := F X + pay q (project L X)

theorem reverse_at (pair : L.Pairwise ParitySite.Apart) (hs : s ∈ L)
    (ex : Exchange S F) (price : ∀ t ∈ L, q t.i = q s.i) (pos : 0 < q s.i)
    (hx : MaxWord S (paidAt L F q) X) (hy : MaxWord S (paidAt L F q) Y)
    (off : project L X s.i = false) (off' : project L Y s.i = false) (diff : X s.i ≠ Y s.i)
    (block : ∀ t ∈ L, s.i ≠ t.i → project L X t.i = true →
      ∀ Z, MaxWord S (paidAt L F q) Z →
      project L Z = flip (project L X) s.i t.i → False) :
    Turn S (paidAt L F q) X s.i s.j := by
  obtain ⟨k,ne,dk,ha,hb,le⟩ := ex X hx.1 Y hy.1 s.i diff
  have a := hx.2 _ ha
  have b := hy.2 _ hb
  unfold paidAt at a b
  by_cases eq : k = s.j
  · subst k
    rw [flip_at pair hs] at a b
    refine ⟨s.distinct,ha,fun Z hz => (hx.2 Z hz).trans ?_⟩
    unfold paidAt
    rw [flip_at pair hs]
    linarith
  obtain ⟨u,feed⟩ := fed L k
  obtain ⟨neq,projected⟩ := flip_other pair hs ne eq feed
  have px := value_flip q (project L X) neq
  have py := value_flip q (project L Y) neq
  rw [projected] at a b
  simp only [rate,directionSign,off,off',Bool.false_eq_true,↓reduceIte,mul_one] at px py
  exfalso
  rcases feed with ⟨rfl,out⟩ | ⟨t,ht,rfl,_⟩
  · rw [outside out] at px py
    cases exk : X k <;> cases eyk : Y k <;>
      simp only [exk,eyk,ne_eq,not_true_eq_false,Bool.false_eq_true,↓reduceIte,mul_one,
        mul_neg] at dk px py <;> linarith
  have on : project L X t.i = true ∧ project L Y t.i = true := by
    rw [price t ht] at px py
    cases e : project L X t.i <;> cases f : project L Y t.i <;>
      simp only [e,f,Bool.false_eq_true,↓reduceIte,mul_one,mul_neg] at px py ⊢ <;>
      first | trivial | linarith
  rw [on.1,price t ht] at px
  rw [on.2,price t ht] at py
  simp only [↓reduceIte,mul_neg,mul_one] at px py
  refine block _ ht neq on.1 _ ⟨ha,fun Z hz => (hx.2 Z hz).trans ?_⟩ (projected X)
  unfold paidAt
  rw [projected]
  linarith

end TriangleFree.ParitySites

namespace TriangleFree.Search.Layout
open TriangleFree.Dual

variable {n m : ℕ} {L : Layout (Port n m)} {S : Domain n m} {G : Table n m ℝ}
    {A : Assignment n m} {v : Fin n} {i j : Fin m} {g : Finset (Port n m)}

theorem Regular.no_transfer (reg : L.Regular S G)
    (peak : ∀ w, MaxWord (S w) (G w) (A w))
    (hg : g ∈ L.groups) (hi : (v,i) ∈ g) (hj : (v,j) ∈ g)
    {U : Word m} (top : MaxWord (S v) (G v) U)
    (off : U i = false) (on : U j = true) (turn : Turn (S v) (G v) U i j) : False := by
  let V : Assignment n m := fun w => if w = v then U else A w
  have best (w) : MaxWord (S w) (G w) (V w) := by
    by_cases h : w = v
    · subst w
      simpa [V] using top
    simpa [V,h] using peak w
  have e : Link S G V (v,i) (v,j) := ⟨rfl,by simpa [V] using turn⟩
  have var := move_neutral best _ _ e
  have change : Changes S G (unit (v,i) - unit (v,j)) 0 := by
    simpa [neutral,V,off,on,CycleOdd.sgn,sub_eq_add_neg] using var
  have bal : L.Balanced (unit (v,i) - unit (v,j)) := by
    constructor
    · intro p
      have move (q) (hq : q ∈ g) : L.wire p = q ↔ p = q := by
        exact ⟨fun h => (L.inv p).symm.trans ((congrArg L.wire h).trans (L.fixed _ hg _ hq)),
          fun h => by rw [h,L.fixed _ hg _ hq]⟩
      simp only [Pi.sub_apply,unit,move _ hi,move _ hj]
    intro h hh
    by_cases eq : h = g
    · subst h
      simp [Finset.sum_sub_distrib,unit,hi,hj]
    have dis := Finset.disjoint_left.mp (L.apart _ hg _ hh (Ne.symm eq))
    simp [Finset.sum_sub_distrib,unit,dis hi,dis hj]
  have no := reg _ change bal (v,i)
  simp [unit,turn.1] at no

end TriangleFree.Search.Layout

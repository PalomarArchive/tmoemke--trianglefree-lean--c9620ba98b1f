-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnTipPlan

@[expose] public section

namespace TriangleFree.Turn.Tip

open Finset
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α} {x a b c d : α}

theorem eq_of_ne {u v w : Bool} (a : u ≠ w) (b : v ≠ w) : u = v := by
  cases u <;> cases v <;> cases w <;> first | rfl | contradiction

theorem only_four (p : Proper P F) (e : Edge F a x) (f : Edge F a b)
    (u : Edge F a c) (v : Edge F a d) (xc : x ≠ c) (bd : b ≠ d)
    (hx : P a x = P a c) (hb : P a b = P a d) (op : P a x ≠ P a b)
    (y : α) (h : Edge F a y) : y = x ∨ y = b ∨ y = c ∨ y = d := by
  by_contra g
  push Not at g
  obtain ⟨yx,yb,yc,yd⟩ := g
  have x' := p.cap a x c y e u h xc (Ne.symm yx) (Ne.symm yc) hx
  have b' := p.cap a b d y f v h bd (Ne.symm yb) (Ne.symm yd) hb
  exact op (eq_of_ne x' b')

theorem hits_at (r : Plan α) (p : Proper P F)
    (tip : ∀ y, Edge F x y → y = a ∨ y = b)
    (all : ∀ y, Edge F a y → y = x ∨ y = b ∨ y = c ∨ y = d)
    (g : Distinct x a b c d)
    (t : r a x b) (u : r a c d) (v : r c a b) (w : r d a b)
    (A : Finset α) (h : A ∈ F) (ha : a ∈ A) : Hits r A := by
  have size := p.size _ h
  have hit {i j k : α} (e : r i j k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (iA : i ∈ A) (jA : j ∈ A) (kA : k ∈ A) : Hits r A := by
    refine ⟨i,j,k,Eq.symm (eq_of_subset_of_card_le ?_ ?_),e⟩
    · exact insert_subset iA (insert_subset jA (singleton_subset_iff.mpr kA))
    · simp [size,ij,ik,jk]
  have third (z : α) : ∃ y ∈ A, y ≠ a ∧ y ≠ z := by
    by_contra! no
    have sub : A ⊆ {a,z} := by
      intro y hy
      by_cases e : y = a
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (no _ hy e)))
    have := (card_le_card sub).trans card_le_two
    omega
  by_cases hx : x ∈ A
  · obtain ⟨y,hy,ya,yx⟩ := third x
    have yb := (tip _ ⟨Ne.symm yx,A,h,hx,hy⟩).resolve_left ya
    exact hit t g.xa.symm g.ab g.xb ha hx (yb ▸ hy)
  have opts (y : α) (hy : y ∈ A) (ya : y ≠ a) : y = b ∨ y = c ∨ y = d :=
    (all y ⟨Ne.symm ya,A,h,ha,hy⟩).resolve_left (fun e => hx (e ▸ hy))
  by_cases hb : b ∈ A
  · obtain ⟨y,hy,ya,yb⟩ := third b
    rcases (opts y hy ya).resolve_left yb with rfl|rfl
    · exact hit v g.ac.symm g.bc.symm g.ab hy ha hb
    · exact hit w g.ad.symm g.bd.symm g.ab hy ha hb
  have second (y : α) (hy : y ∈ A) (ya : y ≠ a) : y = c ∨ y = d :=
    (opts y hy ya).resolve_left (fun e => hb (e ▸ hy))
  obtain ⟨y,hy,ya,yc⟩ := third c
  obtain ⟨z,hz,za,zd⟩ := third d
  have yd := (second y hy ya).resolve_left yc
  have zc := (second z hz za).resolve_right zd
  exact hit u g.ac g.ad g.cd ha (zc ▸ hz) (yd ▸ hy)

theorem all_hits (p : Proper P F)
    (tip : ∀ y, Edge F x y → y = a ∨ y = b)
    (left : ∀ y, Edge F a y → y = x ∨ y = b ∨ y = c ∨ y = d)
    (right : ∀ y, Edge F b y → y = x ∨ y = a ∨ y = c ∨ y = d)
    (g : Distinct x a b c d)
    (A : Finset α) (h : A ∈ F) (touch : a ∈ A ∨ b ∈ A) : Hits (repair x a b c d) A := by
  rcases touch with ha|hb
  · apply hits_at _ p tip left g _ _ _ _ A h ha <;> simp [repair,pair]
  · have g' : Distinct x b a c d :=
      ⟨g.xb,g.xa,g.xc,g.xd,g.ab.symm,g.bc,g.bd,g.ac,g.ad,g.cd⟩
    apply hits_at _ p (fun y e => (tip y e).symm) right g' _ _ _ _ A h hb <;> simp [repair,pair]

end TriangleFree.Turn.Tip

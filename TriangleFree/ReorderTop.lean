-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReorderChange

@[expose] public section

/-!
For independent unabsorbed top sites, keep arbitrary linear prices
on the exterior arguments. The marks all have the same positive
price. Free regularity applies to the stored table before prices.
-/
namespace TriangleFree.ParitySites
variable {m : ℕ} {L : List (ParitySite m)} {s : ParitySite m}
    {S : Finset (Word m)} {F G : Word m → ℝ} {q : Prices ℝ m} {X Y : Word m}

theorem paid_attains (fiber : FiberMax S F (project L) G)
    (hx : MaxWord S (paidAt L F q) X) : G (project L X) = F X := by
  obtain ⟨Y,hy,eq,fy⟩ := fiber.attained _ (Finset.mem_image_of_mem _ hx.1)
  have ub := hx.2 Y hy
  rw [paidAt,paidAt,fy,eq] at ub
  exact le_antisymm (le_of_add_le_add_right ub) (fiber.bound X hx.1)

theorem top_pair (pair : L.Pairwise ParitySite.Apart) (hs : s ∈ L)
    (ex : Exchange S F) (fiber : FiberMax S F (project L) G)
    (price : ∀ t ∈ L, q t.i = q s.i) (pos : 0 < q s.i)
    (hx : MaxWord S (paidAt L F q) X) (hy : MaxWord S (paidAt L F q) Y)
    (off : project L X s.i = false) (off' : project L Y s.i = false)
    (diff : X s.i ≠ Y s.i)
    (free : ∀ t ∈ L, s.i ≠ t.i → ∀ A ∈ S.image (project L),
      flip A s.i t.i ∈ S.image (project L) → G (flip A s.i t.i) ≠ G A) :
    Turn S (paidAt L F q) X s.i s.j ∧ F (flip X s.i s.j) = F X := by
  have turn : Turn S (paidAt L F q) X s.i s.j := by
    refine reverse_at pair hs ex price pos hx hy off off' diff ?_
    intro t ht ne on Z hz hz'
    have gain := value_flip q (project L X) ne
    simp only [rate,directionSign,off,on,Bool.false_eq_true,↓reduceIte,mul_one,
      mul_neg,price t ht] at gain
    have tie := le_antisymm (hx.2 Z hz.1) (hz.2 X hx.1)
    rw [paidAt,paidAt,hz'] at tie
    refine free _ ht ne _ (Finset.mem_image_of_mem _ hx.1) ?_ ?_
    · rw [← hz']
      exact Finset.mem_image_of_mem _ hz.1
    rw [← hz',paid_attains fiber hz,paid_attains fiber hx]
    linarith
  refine ⟨turn,?_⟩
  rw [← paid_attains fiber turn.2,flip_at pair hs,paid_attains fiber hx]

end TriangleFree.ParitySites

namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {A : Assignment n m}
    {L : Layout (Port n m)} (T : L.Round k) {c : Port n m → Bool}

theorem certified_top (pos : 0 < k) (gate : T.AtGates) (across : T.Across (directions A c))
    (base : accepts S A) (ex : ∀ v, Exchange (S v) (G v))
    (reg : (T.next pos).FreeRegular (T.dom A S) (T.score A S G) {T.fresh})
    (q : Fin n → Prices ℝ m)
    (price : ∀ v, ∀ s ∈ T.sites A v, 0 < q v s.i ∧ ∀ t ∈ T.sites A v, q v t.i = q v s.i)
    (refs : ∀ v, ∀ s ∈ T.sites A v, ∃ X Y,
      MaxWord (S v) (ParitySites.paidAt (T.sites A v) (G v) (q v)) X ∧
      MaxWord (S v) (ParitySites.paidAt (T.sites A v) (G v) (q v)) Y ∧
      T.proj A v X s.i = false ∧ T.proj A v Y s.i = false ∧ X s.i ≠ Y s.i) :
    T.Certified A S G c := by
  refine T.certified_of_zeroPair gate across base ?_
  intro v s hs
  obtain ⟨X,Y,hx,hy,off,off',diff⟩ := refs v s hs
  obtain ⟨positive,equal⟩ := price v s hs
  have post : accepts (T.dom A S) (T.project A A) :=
    fun w => Finset.mem_image_of_mem _ (base w)
  have mark (t) (ht : t ∈ T.sites A v) :
      ∃ g ∈ (T.next pos).groups, g ∈ ({T.fresh} : Finset _) ∧ (v,t.i) ∈ g := by
    obtain ⟨_,hl,_⟩ := T.mem_sites A ht
    exact ⟨T.fresh,(T.mem_next pos).mpr (.inl rfl),Finset.mem_singleton_self _,
      T.fresh_of_left hl⟩
  obtain ⟨turn,eq⟩ := ParitySites.top_pair (T.sites_pairwise A v) hs (ex v)
    (T.fiber A S G v) equal positive hx hy off off' diff
    (fun t ht _ => reg.no_flip post (mark s hs) (mark t ht))
  exact ⟨X,hx.1,off,turn.2.1,eq⟩

end TriangleFree.Search.Layout.Round

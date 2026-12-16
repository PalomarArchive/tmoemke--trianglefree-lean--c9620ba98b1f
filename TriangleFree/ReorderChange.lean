-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleUnique
public import TriangleFree.ReorderFiber

@[expose] public section

/-!
Post-block free regularity forbids equal-value flips even if the
two marks have different centers. Conversely, an equal-value flip
of the children in the reference parity gives the signed neutral
variation needed by the integer correction argument.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {A : Assignment n m}
    {L : Layout (Port n m)} {E : Finset (Finset (Port n m))}

theorem FreeRegular.no_flip (reg : L.FreeRegular S G E) (base : accepts S A)
    {v : Fin n} {i j : Fin m}
    (hi : ∃ g ∈ L.groups, g ∈ E ∧ (v,i) ∈ g)
    (hj : ∃ g ∈ L.groups, g ∈ E ∧ (v,j) ∈ g)
    (X : Word m) (hx : X ∈ S v) (hy : flip X i j ∈ S v) :
    G v (flip X i j) ≠ G v X := by
  intro tie
  obtain ⟨g,hg,eg,ig⟩ := hi
  obtain ⟨h,hh,eh,jh⟩ := hj
  have eq : flip X i j = X := by
    refine reg.local_unique base hy hx tie ?_ ?_
    · intro l hl
      have a : l ≠ i := fun e => hl (e.symm ▸ L.fixed _ hg _ ig)
      have b : l ≠ j := fun e => hl (e.symm ▸ L.fixed _ hh _ jh)
      simp [flip,a,b]
    intro r hr er
    have gi := Finset.disjoint_left.mp (L.apart _ hg _ hr (fun e => er (e ▸ eg))) ig
    have hj := Finset.disjoint_left.mp (L.apart _ hh _ hr (fun e => er (e ▸ eh))) jh
    refine Finset.sum_eq_zero fun ⟨w,l⟩ hl => ?_
    by_cases e : w = v
    · subst w
      have a : l ≠ i := fun e => gi (e ▸ hl)
      have b : l ≠ j := fun e => hj (e ▸ hl)
      simp [flip,a,b]
    simp [e]
  simpa [flip] using congrFun eq i

namespace Round

private theorem neutral_pair {W : Assignment n m} (base : accepts S W) {v : Fin n} {i j : Fin m}
    (ne : i ≠ j) {X : Word m} (hx : X ∈ S v) (hy : flip X i j ∈ S v)
    (eq : G v (flip X i j) = G v X)
    (hi : X i = A v i) (hj : X j = A v j) :
    neutral S G (CycleOdd.sgn (A v i) • unit (v,i) + CycleOdd.sgn (A v j) • unit (v,j)) := by
  let B (Y : Word m) := fun w => if w = v then Y else W w
  have mem (Y) (h : Y ∈ S v) : accepts S (B Y) := by
    intro w
    by_cases e : w = v
    · simpa [B,e] using h
    simpa [B,e] using base w
  have equal : eval (B (flip X i j)) G = eval (B X) G := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases e : w = v
    · simpa [B,e] using eq
    simp [B,e]
  have move := Changes.pair _ _ (mem _ hy) (mem _ hx) (G := G)
  have diff : change (B (flip X i j)) (B X) =
      CycleOdd.sgn (A v i) • unit (v,i) + CycleOdd.sgn (A v j) • unit (v,j) := by
    funext ⟨w,l⟩
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    by_cases e : w = v
    · subst w
      by_cases a : l = i
      · subst l
        cases h : A v i <;> simp [change,B,unit,flip,ne,hi,h,CycleOdd.sgn]
      by_cases b : l = j
      · subst l
        cases h : A v j <;> simp [change,B,unit,flip,a,hj,h,CycleOdd.sgn]
      simp [change,B,unit,flip,a,b]
    simp [change,B,unit,e]
  rw [equal,sub_self,diff] at move
  exact move

variable (T : L.Round k) {c : Port n m → Bool}

def ZeroPair (A : Assignment n m) (S : Domain n m) (G : Table n m ℝ) :=
  ∀ v, ∀ s ∈ T.sites A v, ∃ U ∈ S v, T.proj A v U s.i = false ∧
    flip U s.i s.j ∈ S v ∧ G v (flip U s.i s.j) = G v U

theorem certified_of_zeroPair (gate : T.AtGates) (across : T.Across (directions A c))
    {W : Assignment n m} (base : accepts S W) (pairs : T.ZeroPair A S G) : T.Certified A S G c := by
  let R (p q : Port n m) := neutral S G (CycleOdd.sgn (A p.1 p.2) • unit p +
    CycleOdd.sgn (A q.1 q.2) • unit q)
  intro a
  refine L.whole_turn (real := neutral S G) (R := R) (b := directions A c)
    Changes.zero (fun _ _ h => h) _ _ ?_
  cases e : T.visit a with
  | some g =>
    obtain ⟨hg,p,hp,q,hq,hl,hr⟩ := T.center a g e
    rw [hl,hr]
    exact ⟨g,hg,hp,hq,across a p q hl hr⟩
  | none =>
    obtain ⟨⟨v,i⟩,⟨w,j⟩,hl,hr⟩ := T.real a e
    have ew : v = w := gate a _ _ hl hr
    subst w
    let t : T.AtVisit v := ⟨a,(i,j),hl,hr⟩
    let s := T.site A v t
    have hs : s ∈ T.sites A v := List.mem_map.mpr ⟨t,by simp,rfl⟩
    obtain ⟨l,r⟩ := T.coords A v t
    change T.C.left a = .inl (v,s.i) at l
    change T.C.right a = .inl (v,s.j) at r
    rw [l,r]
    obtain ⟨U,hu,off,hy,eq⟩ := pairs v s hs
    rw [(T.simultaneous A U a l r).1] at off
    by_cases hi : U s.i = A v s.i
    · have hj : U s.j = A v s.j :=
        (by decide : ∀ a b x y : Bool, xor (xor a b) (xor x y) = false → x = a → y = b)
          _ _ _ _ off hi
      exact neutral_pair (A := A) base s.distinct hu hy eq hi hj
    have rev : flip (flip U s.i s.j) s.i s.j = U := by
      funext a
      simp only [flip]
      split <;> simp
    have hj : U s.j ≠ A v s.j :=
      (by decide : ∀ a b x y : Bool, xor (xor a b) (xor x y) = false → x ≠ a → y ≠ b)
        _ _ _ _ off hi
    exact neutral_pair (A := A) base s.distinct hy (by rwa [rev]) (by rw [rev,eq])
      (by simpa [flip] using (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ hi)
      (by simpa [flip] using (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ hj)

end Round
end TriangleFree.Search.Layout

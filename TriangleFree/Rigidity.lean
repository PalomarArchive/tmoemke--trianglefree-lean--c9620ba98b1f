-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Transition

@[expose] public section

/-!
Two words in the same projection fiber. In reference coordinates the
sum of the differences between the left and right changes is divisible
by four. Reversing just one selected site would contribute two.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual TriangleFree.CycleOdd

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {A X Y : Assignment n m}
    {L : Layout (Port n m)} (T : L.Round k) {c : Port n m → Bool}

def signedChange (A X Y : Assignment n m) (c : Port n m → Bool)
    (z : Port n m ⊕ Port n m) : ℤ :=
  sgn (directions A c z) * Sum.elim (change X Y) 0 z

theorem divisible_four (ok : T.Allowed A c S G) (reg : L.Regular S G)
    (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (hx : accepts S X) (hy : accepts S Y) (same : T.project A X = T.project A Y)
    (tie : eval X G = eval Y G) :
    ∃ d : ℤ, (∑ i, (signedChange A X Y c (T.C.left i) -
      signedChange A X Y c (T.C.right i))) = 4*d := by
  let x : Port n m ⊕ Port n m → ℤ := Sum.elim (change X Y) 0
  have real : neutral S G (change X Y) := by
    simpa only [neutral,tie,sub_self] using Changes.pair X Y hx hy (G := G)
  have old : L.Whole (neutral S G) x := ⟨real,by simp [x,Centered]⟩
  have zero (u) (h : T.off u) : x u = 0 := by
    rcases u with p | p
    · have e := (T.project_outside A X p h).symm.trans
        ((congrFun (congrFun same p.1) p.2).trans (T.project_outside A Y p h))
      simp [x,change,e]
    rfl
  have parity (i : Fin k) : Even (x (T.C.left i) - x (T.C.right i) - (0 : ℤ)) := by
    cases t : T.visit i with
    | none =>
      obtain ⟨p,q,hl,hr⟩ := T.real i t
      have e := ((T.lift_pair A ok.gate X Y).2 i p q hl hr).1
      rw [same] at e
      rw [hl,hr]
      simpa only [x,Sum.elim_inl,change,sub_self] using e
    | some g =>
      obtain ⟨_,p,_,q,_,hl,hr⟩ := T.center i g t
      simp [hl,hr,x]
  obtain ⟨z,corr,bal,_,_,four⟩ := T.C.rectify_signed (directions A c) L.mate_inv ok.last x
    (fun _ => 0) (L.Whole (neutral S G)) (L.whole_add neutral_add)
    (L.whole_scale neutral_scale) ⟨Changes.zero,by simp [Centered]⟩
    (T.certify peak ok.turns) (fun u h => (zero _ h).trans (zero _ ((T.off_mate u).mpr h)).symm)
    parity (by simp)
  have whole := L.whole_add neutral_add _ _ corr old
  rw [sub_add_cancel] at whole
  exact four (L.whole_even reg z whole bal)

private theorem sign_zero (a b x y u v : Bool)
    (off : xor (xor a b) (xor x y) = false) (off' : xor (xor a b) (xor u v) = false) :
    sgn a * ((if x then 1 else 0) - (if u then 1 else 0)) -
      sgn b * ((if y then 1 else 0) - (if v then 1 else 0)) = 0 := by
  revert a b x y u v
  decide

private theorem sign_one (a b x y u v : Bool)
    (on : xor (xor a b) (xor x y) = true) (on' : xor (xor a b) (xor u v) = true)
    (d : ℤ) (eq : sgn a * ((if x then 1 else 0) - (if u then 1 else 0)) -
      sgn b * ((if y then 1 else 0) - (if v then 1 else 0)) = 4*d) : x = u ∧ y = v := by
  have h : ∀ a b x y u v : Bool, xor (xor a b) (xor x y) = true →
      xor (xor a b) (xor u v) = true →
      sgn a * ((if x then 1 else 0) - (if u then 1 else 0)) -
        sgn b * ((if y then 1 else 0) - (if v then 1 else 0)) ≡ 0 [ZMOD 4] →
      x = u ∧ y = v := by decide
  exact h _ _ _ _ _ _ on on' (by rw [eq]; simp [Int.ModEq])

/-- For all other real visits, the output is zero or the two child
bits have already been fixed. Other gates may have selected sites. -/
theorem selected_rigid (ok : T.Allowed A c S G) (reg : L.Regular S G)
    (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (hx : accepts S X) (hy : accepts S Y) (same : T.project A X = T.project A Y)
    (tie : eval X G = eval Y G)
    (j : Fin k) {p q : Port n m} (hl : T.C.left j = .inl p) (hr : T.C.right j = .inl q)
    (one : T.project A X p.1 p.2 = true)
    (rest : ∀ i, i ≠ j → ∀ u v : Port n m, T.C.left i = .inl u → T.C.right i = .inl v →
      T.project A X u.1 u.2 = false ∨ (X u.1 u.2 = Y u.1 u.2 ∧ X v.1 v.2 = Y v.1 v.2)) :
    X p.1 p.2 = Y p.1 p.2 ∧ X q.1 q.2 = Y q.1 q.2 := by
  obtain ⟨d,h⟩ := T.divisible_four ok reg peak hx hy same tie
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · rw [hl,hr] at h
    have one' := one
    rw [same] at one'
    exact sign_one _ _ _ _ _ _
      ((T.project_pair A ok.gate X j hl hr).1.symm.trans one)
      ((T.project_pair A ok.gate Y j hl hr).1.symm.trans one') d h
  intro i _ ne
  cases t : T.visit i with
  | none =>
    obtain ⟨u,v,l,r⟩ := T.real i t
    rw [l,r]
    rcases rest i ne u v l r with z | ⟨e,f⟩
    · have z' := z
      rw [same] at z'
      exact sign_zero _ _ _ _ _ _
        ((T.project_pair A ok.gate X i l r).1.symm.trans z)
        ((T.project_pair A ok.gate Y i l r).1.symm.trans z')
    simp [signedChange,change,e,f]
  | some g =>
    obtain ⟨_,u,_,v,_,l,r⟩ := T.center i g t
    simp [l,r,signedChange]

end TriangleFree.Search.Layout.Round

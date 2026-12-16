-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Rigidity

@[expose] public section

/-!
Rigidity from an algebraic certificate, independent of price optimality.
For two words in one projection fiber the reference-coordinate
sum of the differences between the left and right changes is divisible
by four. Reversing just one selected site would contribute two.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual TriangleFree.CycleOdd

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {A X Y : Assignment n m}
    {L : Layout (Port n m)} (T : L.Round k) {c : Port n m → Bool}

theorem divisible_four_certified (gate : T.AtGates) (last : T.Last (directions A c))
    (cert : T.Certified A S G c) (reg : L.Regular S G)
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
      have e := ((T.lift_pair A gate X Y).2 i p q hl hr).1
      rw [same] at e
      rw [hl,hr]
      simpa only [x,Sum.elim_inl,change,sub_self] using e
    | some g =>
      obtain ⟨_,p,_,q,_,hl,hr⟩ := T.center i g t
      simp [hl,hr,x]
  obtain ⟨z,corr,bal,_,_,four⟩ := T.C.rectify_signed (directions A c) L.mate_inv last x
    (fun _ => 0) (L.Whole (neutral S G)) (L.whole_add neutral_add)
    (L.whole_scale neutral_scale) ⟨Changes.zero,by simp [Centered]⟩
    cert (fun u h => (zero _ h).trans (zero _ ((T.off_mate u).mpr h)).symm)
    parity (by simp)
  have whole := L.whole_add neutral_add _ _ corr old
  rw [sub_add_cancel] at whole
  exact four (L.whole_even reg z whole bal)

private theorem cert_sign_zero (a b x y u v : Bool)
    (off : xor (xor a b) (xor x y) = false) (off' : xor (xor a b) (xor u v) = false) :
    sgn a * ((if x then 1 else 0) - (if u then 1 else 0)) -
      sgn b * ((if y then 1 else 0) - (if v then 1 else 0)) = 0 := by
  revert a b x y u v
  decide

private theorem cert_sign_one (a b x y u v : Bool)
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
theorem selected_rigid_certified (gate : T.AtGates) (last : T.Last (directions A c))
    (cert : T.Certified A S G c) (reg : L.Regular S G)
    (hx : accepts S X) (hy : accepts S Y) (same : T.project A X = T.project A Y)
    (tie : eval X G = eval Y G)
    (j : Fin k) {p q : Port n m} (hl : T.C.left j = .inl p) (hr : T.C.right j = .inl q)
    (one : T.project A X p.1 p.2 = true)
    (rest : ∀ i, i ≠ j → ∀ u v : Port n m, T.C.left i = .inl u → T.C.right i = .inl v →
      T.project A X u.1 u.2 = false ∨ (X u.1 u.2 = Y u.1 u.2 ∧ X v.1 v.2 = Y v.1 v.2)) :
    X p.1 p.2 = Y p.1 p.2 ∧ X q.1 q.2 = Y q.1 q.2 := by
  obtain ⟨d,h⟩ := T.divisible_four_certified gate last cert reg hx hy same tie
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · rw [hl,hr] at h
    have one' := one
    rw [same] at one'
    exact cert_sign_one _ _ _ _ _ _
      ((T.project_pair A gate X j hl hr).1.symm.trans one)
      ((T.project_pair A gate Y j hl hr).1.symm.trans one') d h
  intro i _ ne
  cases t : T.visit i with
  | none =>
    obtain ⟨u,v,l,r⟩ := T.real i t
    rw [l,r]
    rcases rest i ne u v l r with z | ⟨e,f⟩
    · have z' := z
      rw [same] at z'
      exact cert_sign_zero _ _ _ _ _ _
        ((T.project_pair A gate X i l r).1.symm.trans z)
        ((T.project_pair A gate Y i l r).1.symm.trans z')
    simp [signedChange,change,e,f]
  | some g =>
    obtain ⟨_,u,_,v,_,l,r⟩ := T.center i g t
    simp [l,r,signedChange]

/-- Equality of the score and projection is needed at just the gate in
question. All other gates can use the first word on both sides. -/
theorem gate_rigid_certified (gate : T.AtGates) (last : T.Last (directions A c))
    (cert : T.Certified A S G c) (reg : L.Regular S G)
    (hx : accepts S X) (hy : accepts S Y) (w : Fin n)
    (same : T.project A X w = T.project A Y w) (tie : G w (X w) = G w (Y w))
    {j : Fin k} {a b : Fin m}
    (l : T.C.left j = .inl (w,a)) (h : T.C.right j = .inl (w,b))
    (one : T.project A X w a = true)
    (single : ∀ t, t ≠ j → ∀ e, T.C.left t = .inl (w,e) → T.project A X w e = false) :
    X w a = Y w a ∧ X w b = Y w b := by
  let R : Assignment n m := fun v => if v = w then Y v else X v
  have hr : accepts S R := by
    intro v
    by_cases e : v = w
    · simpa only [R,ite_eq_left e] using hy v
    simpa only [R,ite_eq_right e] using hx v
  have proj : T.project A X = T.project A R := by
    funext v
    by_cases e : v = w
    · subst v
      simpa [project,R] using same
    simp [project,R,e]
  have equal : eval X G = eval R G := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases e : v = w
    · subst v
      simpa [R] using tie
    simp [R,e]
  have other : ∀ t, t ≠ j → ∀ p q : Port n m, T.C.left t = .inl p → T.C.right t = .inl q →
      T.project A X p.1 p.2 = false ∨ (X p.1 p.2 = R p.1 p.2 ∧ X q.1 q.2 = R q.1 q.2) := by
    intro t ne p q hp hq
    by_cases e : p.1 = w
    · left
      rw [e]
      exact single t ne p.2 (by rw [hp,← e])
    right
    have e' : q.1 ≠ w := fun f => e ((gate t p q hp hq).trans f)
    simp [R,e,e']
  simpa [R] using T.selected_rigid_certified gate last cert reg hx hr proj equal j l h one other

end TriangleFree.Search.Layout.Round

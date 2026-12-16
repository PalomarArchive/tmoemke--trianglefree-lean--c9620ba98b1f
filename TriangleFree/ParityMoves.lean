-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ParityBasic

@[expose] public section

/-! Two-coordinate changes after parity projection. -/
namespace TriangleFree.Parity
variable {m : ℕ} {i j k t : Fin m} {X Y : Word m}

def side (i j : Fin m) (X : Word m) := xor (X i) (X j)

theorem dist_change (X : Word m) (h : i ≠ j) : dist X (flip X i j) = 2 := by
  have he (k : Fin m) : (if X k = flip X i j k then 0 else 1 : ℕ) =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    by_cases hk : k = i
    · subst k
      cases hi : X i <;> simp [flip, hi, h]
    by_cases hj : k = j
    · subst k
      cases hv : X j <;> simp [flip, hv, hk]
    simp [flip, hk, hj]
  simp [dist, he, Finset.sum_add_distrib]

theorem change_ne (X : Word m) (i j : Fin m) : flip X i j ≠ X := by
  intro h
  have eq := congrFun h i
  cases hi : X i <;> simp [flip, hi] at eq

theorem two_changes (X : Word m) (hi : k ≠ i) (hj : t ≠ i) (h : k ≠ t) :
    flip X i t = flip (flip X i k) k t := by
  funext a
  by_cases e : a = i
  · subst a
    simp [flip, hi.symm, hj.symm]
  by_cases g : a = k
  · subst a
    simp [flip, hi, h]
  simp [flip, e, g]

theorem outside (hp : side i j X = side i j Y)
    (hne : parWord i j X ≠ parWord i j Y) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ X k ≠ Y k := by
  by_contra! h
  apply hne
  funext a
  by_cases ha : a = i
  · subst a
    simpa [parWord, side] using hp
  by_cases hb : a = j
  · subst a; simp [parWord, ha]
  simp [parWord, ha, hb, h a ha hb]

theorem outside_flip (X : Word m) (hk : k ≠ i) (hk' : k ≠ j)
    (ht : t ≠ i) (ht' : t ≠ j) :
    side i j (flip X k t) = side i j X ∧
    parWord i j (flip X k t) = flip (parWord i j X) k t := by
  constructor
  · simp [side, flip, hk.symm, hk'.symm, ht.symm, ht'.symm]
  funext a
  by_cases e : a = i
  · subst a
    simp [parWord, flip, hk.symm, hk'.symm, ht.symm, ht'.symm]
  by_cases g : a = j
  · subst a; simp [parWord, e, hk'.symm, ht'.symm, flip]
  simp [parWord, e, g, flip]

theorem between (hp : side i j X ≠ side i j Y) :
    ∃ k, (k = i ∨ k = j) ∧ X k ≠ Y k ∧
      (k ≠ i → X i = Y i) ∧ (k ≠ j → X j = Y j) := by
  by_cases hi : X i = Y i
  · have hj : X j ≠ Y j := by
      intro h
      exact hp (by simp [side, hi, h])
    exact ⟨j, Or.inr rfl, hj, fun _ => hi, fun h => (h rfl).elim⟩
  have hj : X j = Y j := by
    unfold side at hp
    revert hi hp
    cases X i <;> cases Y i <;> cases X j <;> cases Y j <;> simp
  exact ⟨i, Or.inl rfl, hi, fun h => (h rfl).elim, fun _ => hj⟩

theorem paired_flip (h : X k ≠ Y k) (hi : k ≠ i → X i = Y i) (hj : k ≠ j → X j = Y j)
    (ht : t ≠ i) (ht' : t ≠ j) :
    flip X k t i = Y i ∧ flip X k t j = Y j := by
  have f (a : Fin m) (ha : k ≠ a → X a = Y a) (hn : t ≠ a) : flip X k t a = Y a := by
    by_cases hc : k = a
    · subst a
      cases hx : X k <;> cases hy : Y k <;> simp [flip, hx, hy] at h ⊢
    simp [flip, Ne.symm hc, hn.symm, ha hc]
  exact ⟨f i hi ht, f j hj ht'⟩

theorem inside_flip (X : Word m) (hij : i ≠ j) (hk : k = i ∨ k = j)
    (ht : t ≠ i) (ht' : t ≠ j) :
    side i j (flip X k t) ≠ side i j X ∧
    parWord i j (flip X k t) = flip (parWord i j X) i t := by
  have sw : side i j (flip X k t) = !(side i j X) := by
    rcases hk with rfl | rfl <;>
      simp [side, flip, ht.symm, ht'.symm, hij, hij.symm]
  constructor
  · rw [sw]
    cases side i j X <;> simp
  funext a
  by_cases e : a = i
  · subst a
    simpa [parWord, flip, side] using sw
  by_cases g : a = j
  · simp [parWord, g, hij.symm, flip, ht'.symm]
  have ne : a ≠ k := fun he => hk.elim (fun h => e (he.trans h)) (fun h => g (he.trans h))
  simp [parWord, e, g, flip, ne]

end TriangleFree.Parity

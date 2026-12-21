-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Exposure

@[expose] public section

/-! A finite criterion for valuated even delta-matroids. If every pair
exposed by additive prices is at distance two, all exchanges hold.
No parity assumption is needed, even for the induction base. -/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
namespace Exposure
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂} {X Y Z : Word m} {i j : Fin m}

theorem symmetric (h : Face X Y Z) : Face Y X Z :=
  fun k e => e.trans (h k e.symm)

theorem closer (h : Face X Y Z) (hz : Z ≠ Y) : dist X Z < dist X Y := by
  rw [← card_support, ← card_support]
  have sub : support X Z ⊆ support X Y := by
    intro k hk
    simpa only [mem_support] using
      (show X k ≠ Y k from fun e => (mem_support _ _ _).mp hk (h k e))
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  obtain ⟨k, ne⟩ := Function.ne_iff.mp hz
  have eq : X k = Z k := by
    by_cases hx : X k = Y k
    · exact h k hx
    cases ex : X k <;> cases ey : Y k <;> cases ez : Z k <;> simp_all
  exact ⟨k, (mem_support _ _ _).mpr (eq ▸ ne), by simp [eq]⟩

theorem swap_dist (X Y : Word m) : dist X Y = dist Y X := by simp [dist, eq_comm]

theorem flip_of_pair (h : support X Y = {i,j}) : flip X i j = Y := by
  funext k
  have mem := mem_support X Y k
  rw [h] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  unfold flip
  simp only [mem]
  cases X k <;> cases Y k <;> simp

omit [IsStrictOrderedRing 𝕂] in
theorem exchange_two (hx : X ∈ S) (hy : Y ∈ S) (hi : X i ≠ Y i)
    (hd : dist X Y = 2) : ExchangeAt S F X Y i := by
  have mem := (mem_support _ _ _).mpr hi
  obtain ⟨j, ne, e⟩ : ∃ j, j ≠ i ∧ support X Y = {i,j} := by
    obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp ((card_support X Y).trans hd)
    rw [eq] at mem
    rcases Finset.mem_insert.mp mem with rfl | m
    · exact ⟨b, ab.symm, eq⟩
    · have h := Finset.mem_singleton.mp m
      subst b
      exact ⟨a, ab, by rw [eq, Finset.pair_comm]⟩
  have rev : support Y X = support X Y := by ext k; simp [ne_comm]
  refine ⟨j, ne, (mem_support _ _ _).mp (by simp [e]), ?_⟩
  rw [flip_of_pair e, flip_of_pair (rev.trans e)]
  exact ⟨hy,hx, by rw [add_comm]⟩

/-- An interior maximum cannot differ from X at i. Exchange with X
would produce a still better word on the same cube face. -/
theorem blocked (p : Prices 𝕂 m) (face : Face X Y Z) (hi : X i ≠ Z i)
    (peak : ∀ W ∈ S, Face X Y W → adjust F p W ≤ adjust F p Z)
    (bad : ∀ j, j ≠ i → X j ≠ Y j → flip X i j ∈ S →
      adjust F p (flip X i j) < adjust F p X)
    (ex : ExchangeAt S F X Z i) : False := by
  obtain ⟨j, ne, hj, ha, hb, score⟩ := ex
  have small := bad j ne (fun e => hj (face j e)) ha
  have inside : Face X Y (flip Z i j) := by
    intro k eq
    have ok : ¬(k = i ∨ k = j) := by
      rintro (rfl | rfl)
      · exact hi (face _ eq)
      · exact hj (face _ eq)
    simpa [flip, ok] using face k eq
  have other := peak _ hb inside
  unfold adjust at small other
  linarith [flip_value_pair p hi hj]

theorem induction_step (crit : TwoMax S F)
    (hx : X ∈ S) (hy : Y ∈ S) (hi : X i ≠ Y i)
    (ih : ∀ A ∈ S, ∀ B ∈ S, dist A B < dist X Y → A i ≠ B i → ExchangeAt S F A B i) :
    ExchangeAt S F X Y i := by
  by_cases hd : dist X Y = 2
  · exact exchange_two hx hy hi hd
  by_contra fail
  obtain ⟨p, tie, bad⟩ := price_witness hi hd fail
  have endpoints (Z) (hz : Z ∈ S) (f : Face X Y Z)
      (peak : ∀ W ∈ S, Face X Y W → adjust F p W ≤ adjust F p Z) : Z = X ∨ Z = Y := by
    by_contra! diff
    by_cases h : X i = Z i
    · have ne := hi.symm.trans_eq h
      have less := closer (symmetric f) diff.1
      rw [swap_dist Y X] at less
      exact blocked p (symmetric f) ne (fun W hw g => peak W hw (symmetric g))
        (fun j nj hj => (bad j nj hj.symm).2) (ih Y hy Z hz less ne)
    exact blocked p f h peak (fun j nj hj => (bad j nj hj).1)
      (ih X hx Z hz (closer f diff.2) h)
  classical
  let T := S.filter (Face X Y)
  obtain ⟨A, ha, maxA⟩ := T.exists_max_image (adjust F p)
    ⟨X, Finset.mem_filter.mpr ⟨hx, fun _ _ => rfl⟩⟩
  obtain ⟨ma,fa⟩ := Finset.mem_filter.mp ha
  have all (W) (hw : W ∈ S) (fw : Face X Y W) : adjust F p W ≤ adjust F p X := by
    have b := maxA W (Finset.mem_filter.mpr ⟨hw,fw⟩)
    rcases endpoints A ma fa (fun _ h f => maxA _ (Finset.mem_filter.mpr ⟨h,f⟩)) with e | e
    · rwa [e] at b
    · rwa [e, ← tie] at b
  apply hd
  apply on_face crit hx hy (fun eq => hi (congrFun eq i)) p tie
  intro Z hz f x y
  by_contra! ge
  exact (endpoints Z hz f (fun W hw g => (all W hw g).trans ge)).elim x y

end Exposure

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}

theorem exchange_of_twoMax (h : TwoMax S F) : Exchange S F := by
  have step (i : Fin m) (d : ℕ) : ∀ X ∈ S, ∀ Y ∈ S,
      dist X Y = d → X i ≠ Y i → ExchangeAt S F X Y i := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro X hx Y hy hd hi
      subst d
      exact Exposure.induction_step h hx hy hi (fun A ha B hb lt => ih _ lt A ha B hb rfl)
  exact fun X hx Y hy i hi => step i _ X hx Y hy rfl hi

end TriangleFree

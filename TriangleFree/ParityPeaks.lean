-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ParityMoves

@[expose] public section

/-! Exchange between the best words on each side of the parity projection. -/
namespace TriangleFree.Parity
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}
    {i j : Fin m} {X Y Z : Word m}

def Peak (i j : Fin m) (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) :=
  X ∈ S ∧ ∀ Y ∈ S, side i j Y = side i j X → F Y ≤ F X

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem peak_transfer (hx : Peak i j S F X) (hy : Y ∈ S)
    (hs : side i j Y = side i j X) (h : F X ≤ F Y) : Peak i j S F Y :=
  ⟨hy, fun A ha hA => (hx.2 A ha (hA.trans hs)).trans h⟩

/-- An exchange at the unique differing inside bit switches the parities.
The individual maxima on the two sides ensure that both outputs are optimal
on their respective sides, regardless of which side has higher value. -/
theorem cross (hij : i ≠ j) (h : Exchange S F)
    (hx : Peak i j S F X) (hz : Peak i j S F Z) (hop : side i j Z ≠ side i j X) :
    ∃ U t, Peak i j S F U ∧ U i = X i ∧ U j = X j ∧
      t ≠ i ∧ parWord i j U = flip (parWord i j Z) i t := by
  obtain ⟨k, hk, dk, hi, hj⟩ := between hop
  obtain ⟨t, htk, dt, hu, hv, gain⟩ := h Z hz.1 X hx.1 k dk
  have ti : t ≠ i := by
    rintro rfl
    exact dt (hi htk.symm)
  have tj : t ≠ j := by
    rintro rfl
    exact dt (hj htk.symm)
  obtain ⟨ui, uj⟩ := paired_flip dk hi hj ti tj
  obtain ⟨vi, vj⟩ := paired_flip dk.symm (fun e => (hi e).symm) (fun e => (hj e).symm) ti tj
  have su : side i j (flip Z k t) = side i j X := by simp [side, ui, uj]
  have sv : side i j (flip X k t) = side i j Z := by simp [side, vi, vj]
  refine ⟨_, t, peak_transfer hx hu su ?_, ui, uj, ti, (inside_flip Z hij hk ti tj).2⟩
  linarith [hz.2 _ hv sv]

/-- If the inside bits agree, the exchange must take place outside. This
also holds if there are no feasible words on the other side. -/
theorem direct (hij : i ≠ j) (h : Exchange S F)
    (hx : Peak i j S F X) (hy : Peak i j S F Y) (hp : side i j X = side i j Y)
    (hne : parWord i j X ≠ parWord i j Y)
    (only : ∀ U, Peak i j S F U → side i j U = side i j X →
      parWord i j U = parWord i j X ∨ parWord i j U = parWord i j Y)
    (same : (X i = Y i ∧ X j = Y j) ∨ ∀ U ∈ S, side i j U = side i j X) :
    dist (parWord i j X) (parWord i j Y) = 2 := by
  obtain ⟨k, ki, kj, dk⟩ := outside hp hne
  obtain ⟨t, htk, dt, hu, hv, gain⟩ := h X hx.1 Y hy.1 k dk
  have hout : ¬(t = i ∨ t = j) := by
    intro ht
    rcases same with he | hall
    · rcases ht with rfl | rfl
      · exact dt he.1
      · exact dt he.2
    · have comm : flip X k t = flip X t k := by
        funext a
        simp [flip, or_comm]
      apply (inside_flip X hij ht ki kj).1
      rw [← comm]
      exact hall _ hu
  obtain ⟨ti, tj⟩ := not_or.mp hout
  obtain ⟨su, qu⟩ := outside_flip X ki kj ti tj
  have sv := (outside_flip Y ki kj ti tj).1
  have peak := peak_transfer hx hu su (by linarith [hy.2 _ hv sv])
  rcases only _ peak su with eq | eq
  · exact (change_ne _ _ _ (qu.symm.trans eq)).elim
  rw [← eq, qu]
  exact dist_change _ htk.symm

theorem dist_reverse (X Y : Word m) : dist X Y = dist Y X := by
  unfold dist
  exact Finset.sum_congr rfl fun k _ => by cases X k <;> cases Y k <;> rfl

/-- If a two-maximizer obstruction exists, any other maximizing lift
agreeing on both inside coordinates must project to the same word. -/
theorem rigid (hij : i ≠ j) (h : Exchange S F)
    (hx : Peak i j S F X) (hne : parWord i j X ≠ parWord i j Y)
    (only : ∀ U, Peak i j S F U → side i j U = side i j X →
      parWord i j U = parWord i j X ∨ parWord i j U = parWord i j Y)
    (bad : dist (parWord i j X) (parWord i j Y) ≠ 2)
    (hu : Peak i j S F Z) (hi : Z i = X i) (hj : Z j = X j) :
    parWord i j Z = parWord i j X := by
  have hs : side i j Z = side i j X := by simp [side, hi, hj]
  rcases only _ hu hs with eq | eq
  · exact eq
  have ne : parWord i j X ≠ parWord i j Z := fun he => hne (he.trans eq)
  have d := direct hij h hx hu hs.symm ne
    (by rw [eq]; exact only) (Or.inl ⟨hi.symm,hj.symm⟩)
  rw [eq] at d
  exact (bad d).elim

/-- If only two projections maximize on a common side and they fail to
be neighbors, each must arise by changing the parity bit and one other
bit of the same opposite-side maximizer. -/
theorem projection_from_opposite (hij : i ≠ j) (h : Exchange S F)
    (hx : Peak i j S F X) (hne : parWord i j X ≠ parWord i j Y)
    (only : ∀ U, Peak i j S F U → side i j U = side i j X →
      parWord i j U = parWord i j X ∨ parWord i j U = parWord i j Y)
    (bad : dist (parWord i j X) (parWord i j Y) ≠ 2)
    (hz : Peak i j S F Z) (hop : side i j Z ≠ side i j X) :
    ∃ t, t ≠ i ∧ parWord i j X = flip (parWord i j Z) i t := by
  obtain ⟨U, t, hu, hi, hj, ti, eq⟩ := cross hij h hx hz hop
  exact ⟨t, ti, (rigid hij h hx hne only bad hu hi hj).symm.trans eq⟩

theorem two_peaks (hij : i ≠ j) (h : Exchange S F)
    (hx : Peak i j S F X) (hy : Peak i j S F Y)
    (hne : parWord i j X ≠ parWord i j Y)
    (only : ∀ U, Peak i j S F U → side i j U = side i j X →
      parWord i j U = parWord i j X ∨ parWord i j U = parWord i j Y) :
    dist (parWord i j X) (parWord i j Y) = 2 := by
  by_contra bad
  by_cases hp : side i j X = side i j Y
  · by_cases hall : ∀ U ∈ S, side i j U = side i j X
    · exact bad (direct hij h hx hy hp hne only (Or.inr hall))
    push Not at hall
    obtain ⟨T, ht, ht'⟩ := hall
    let B := S.filter fun U => side i j U = side i j T
    obtain ⟨Z,hz,large⟩ := B.exists_max_image F ⟨T, Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
    obtain ⟨zs, zp⟩ := Finset.mem_filter.mp hz
    have peak : Peak i j S F Z := ⟨zs, fun _ hu he =>
      large _ (Finset.mem_filter.mpr ⟨hu, he.trans zp⟩)⟩
    have ne : side i j Z ≠ side i j X := fun e => ht' (zp.symm.trans e)
    obtain ⟨k,ki,ek⟩ := projection_from_opposite hij h hx hne only bad peak ne
    have rev : dist (parWord i j Y) (parWord i j X) ≠ 2 := by
      rw [dist_reverse]
      exact bad
    obtain ⟨t,ti,et⟩ := projection_from_opposite hij h hy hne.symm
      (fun U hu hs => (only U hu (hs.trans hp.symm)).symm) rev peak
      (fun e => ne (e.trans hp.symm))
    have kt : k ≠ t := by
      rintro rfl
      exact hne (ek.trans et.symm)
    apply bad
    rw [ek, et, two_changes _ ki ti kt]
    exact dist_change _ kt
  · obtain ⟨t,ti,et⟩ := projection_from_opposite hij h hx hne only bad hy (Ne.symm hp)
    apply bad
    rw [dist_reverse, et]
    exact dist_change _ ti.symm

end TriangleFree.Parity

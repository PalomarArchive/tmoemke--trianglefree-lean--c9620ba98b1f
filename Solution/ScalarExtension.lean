-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
A finite family of strict sign conditions survives a rational-linear
map to the rationals. A basis is used only in the proof. Specifying
one strict sign gives an open condition on finitely many basis values.
-/
namespace RationalExtension
open Filter Topology

theorem positive_map (U : Finset ℝ) :
    ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, 0 < x → 0 < p x := by
  classical
  let I := ↥(Module.Basis.ofVectorSpaceIndex ℚ ℝ)
  let b : Module.Basis I ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  let F (x : ℝ) (v : I → ℝ) := b.constr ℚ v x
  have cont (x : ℝ) : Continuous (F x) := by
    simp only [F, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have he (x : ℝ) : F x b = x := by
    have hb : b.constr ℚ (b : I → ℝ) = LinearMap.id := b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)
    exact DFunLike.congr_fun hb x
  have near : ∀ᶠ v in 𝓝 (b : I → ℝ), ∀ x ∈ U, 0 < x → 0 < F x v := by
    refine U.eventually_all.mpr fun x _ => ?_
    by_cases h : 0 < x
    · exact ((cont x).continuousAt.eventually (Ioi_mem_nhds (show 0 < F x b by rwa [he]))).mono
        fun _ hv _ => hv
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have dense : DenseRange (Pi.map (fun _ : I => (fun r : ℚ => (r : ℝ)))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨v,hv⟩ := dense.mem_nhds near
  refine ⟨b.constr ℚ v, fun x hx pos => ?_⟩
  have hp := hv x hx pos
  have heq : ((b.constr ℚ v x : ℚ) : ℝ) = F x (Pi.map (fun _ : I => (fun r : ℚ => (r : ℝ))) v) := by
    simp only [F, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def,
      Pi.map_apply, Rat.cast_id, Rat.cast_sum, Rat.cast_mul]
  exact_mod_cast (show 0 < ((b.constr ℚ v x : ℚ) : ℝ) by rw [heq]; exact hp)

open Finset

/-- Transfer a conic property from rational images to the original vector.
Track the nonnegative slacks and the absolute values of its coordinates.
Each subtraction makes at least one tracked number zero. -/
theorem transfer {m : ℕ} (y : Fin m → ℝ) (s : Finset ℝ)
    (P : (Fin m → ℝ) → Prop) (hz : P 0)
    (hq : ∀ f : ℝ →ₗ[ℚ] ℚ, (∀ x ∈ s, 0 ≤ x → 0 ≤ f x) → P (fun i => (f (y i) : ℝ)))
    (hadd : ∀ u v, P u → P v → P (u + v))
    (hsmul : ∀ (c : ℝ) u, 0 ≤ c → P u → P (c • u)) :
    P y := by
  classical
  let S := s.filter (0 ≤ ·) ∪ univ.image (fun i => |y i|)
  let supp (g : ℝ →ₗ[ℚ] ℝ) := S.filter (fun x => 0 < g x)
  suffices go : ∀ g : ℝ →ₗ[ℚ] ℝ, (∀ x ∈ S, 0 ≤ g x) → P (fun i => g (y i)) by
    refine go LinearMap.id fun x hx => ?_
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp hx).2
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact abs_nonneg _
  intro g hg
  generalize hs : supp g = A
  induction A using Finset.strongInductionOn generalizing g with
  | _ A ih =>
    subst A
    by_cases h : (supp g).Nonempty
    case neg =>
      suffices zero : (fun i => g (y i)) = 0 by rwa [zero]
      funext i
      have hx : |y i| ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
      have ha := le_antisymm (not_lt.mp fun hp => h ⟨_,mem_filter.mpr ⟨hx,hp⟩⟩) (hg _ hx)
      rcases le_total 0 (y i) with hi|hi
      · rwa [abs_of_nonneg hi] at ha
      · rwa [abs_of_nonpos hi,map_neg,neg_eq_zero] at ha
    obtain ⟨p,hp⟩ := positive_map (S.image g)
    let f := p.comp g
    let u := (Algebra.linearMap ℚ ℝ).comp f
    have hu (x) : u x = (f x : ℝ) := by simp [u]
    have pos (x) (hx : x ∈ supp g) : 0 < u x := by
      obtain ⟨hx,hpos⟩ := mem_filter.mp hx
      exact (hu x).symm ▸ Rat.cast_pos.mpr (hp _ (mem_image_of_mem g hx) hpos)
    have hqu : P (fun i => u (y i)) := by
      simp only [hu]
      apply hq
      intro x hx hpos
      have hs : x ∈ S := mem_union_left _ (mem_filter.mpr ⟨hx,hpos⟩)
      rcases (hg x hs).eq_or_lt with he|hl
      · simp [f,← he]
      · exact (hp _ (mem_image_of_mem g hs) hl).le
    obtain ⟨a,ha,hmin⟩ := (supp g).exists_min_image (fun x => g x / u x) h
    let c := g a / u a
    have hc : 0 ≤ c := div_nonneg (hg _ (mem_filter.mp ha).1) (pos a ha).le
    let r := g - c • u
    have hr (x) : r x = g x - c * u x := rfl
    have vanish (x) (hx : 0 = g x) : r x = 0 := by simp [hr,hu,f,← hx]
    have nonneg (x) (hx : x ∈ S) : 0 ≤ r x := by
      rcases (hg x hx).eq_or_lt with he|hl
      · exact (vanish x he).ge
      · have hm : x ∈ supp g := mem_filter.mpr ⟨hx,hl⟩
        exact sub_nonneg.mpr ((le_div_iff₀ (pos x hm)).mp (hmin x hm))
    have less : supp r ⊂ supp g := by
      refine ⟨fun x hx => ?_,fun hsub => ?_⟩
      · obtain ⟨hx,hrx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,(hg x hx).lt_of_ne fun he => hrx.ne (vanish x he).symm⟩
      · have zero : r a = 0 := by rw [hr,show c = _ from rfl,div_mul_cancel₀ _ (pos a ha).ne',sub_self]
        exact (mem_filter.mp (hsub ha)).2.ne zero.symm
    have sum := hadd _ _ (ih _ less r nonneg rfl) (hsmul c _ hc hqu)
    simpa [show (fun i => r (y i)) = (fun i => g (y i)) - c • (fun i => u (y i)) from rfl]
      using sum

end RationalExtension

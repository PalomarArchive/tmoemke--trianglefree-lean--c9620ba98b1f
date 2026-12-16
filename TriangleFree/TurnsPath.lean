-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnsFlex
public import TriangleFree.TurnsRates
public import TriangleFree.ParitySites

@[expose] public section

/-!
References along a path. A price change depends only on the active
arguments. Thus a surviving zero witness at the top transports its
entire maximizing fiber, including both references. We need no
subdivision at crossings of the scores of individual lifts.
-/
namespace TriangleFree.Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]

variable {m d : ℕ} {S : Finset (Word m)} {F H G : Word m → 𝕂}
  {X Y : Word m} {i j : Fin m} {active expose : Word m → Word m}
  {out : Word m → Fin (d+1) → ZMod 2} {ori : Word m → Bool} {t : Fin (d+1)}

/-- Positions on the path are numbered from the bottom. The chosen child
is the next output below, or the prescribed orientation at the bottom. -/
def branchBit (out : Word m → Fin (d+1) → ZMod 2) (ori : Word m → Bool)
    (t : Fin (d+1)) (X : Word m) : Bool :=
  if h : 0 < t.val then decide (out X ⟨t.val - 1, by omega⟩ ≠ 0) else ori X

/-- Flexibility at one site, expressed in the original coordinates.
Its exposed pair is reversible whenever the output is zero. The first
of these two coordinates is the child on the path. -/
def PathTurn (S : Finset (Word m)) (F : Word m → 𝕂) (active : Word m → Word m)
    (out : Word m → Fin (d+1) → ZMod 2) (ori : Word m → Bool) (t : Fin (d+1)) : Prop :=
  ∃ (f : Word m → Word m) (K : Word m → 𝕂) (u v : Fin m),
    FiberMax S F f K ∧ (∀ X ∈ S, branchBit out ori t X = f X u) ∧
    (∀ X ∈ S, ∀ Y ∈ S, f Y = flip (f X) u v →
      active Y = active X ∧ ∀ s, t ≤ s → out Y s = out X s) ∧
    ∀ X, MaxWord S F X → out X t = 0 → Turn (S.image f) K (f X) u v

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem PathTurn.choose (h : PathTurn S F active out ori t)
    (hx : MaxWord S F X) (hz : out X t = 0) (r : Bool) :
    ∃ Y, MaxWord S F Y ∧ active Y = active X ∧
      (∀ s, t ≤ s → out Y s = out X s) ∧ branchBit out ori t Y = r := by
  by_cases he : branchBit out ori t X = r
  · exact ⟨X,hx,rfl,fun _ _ => rfl,he⟩
  obtain ⟨f,K,u,v,hf,hb,hp,ht⟩ := h
  obtain ⟨Y,hy,ey,_⟩ := hf.lift (ht X hx hz).2
  obtain ⟨keep,keep'⟩ := hp X hx.1 Y hy.1 ey
  refine ⟨Y,hy,keep,keep',?_⟩
  rw [hb X hx.1] at he
  simp [hb Y hy.1, ey, flip]
  cases r <;> simp_all

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
/-- At each site both orientations can be reached with zero output
from there to the top, within the given active fiber. -/
theorem path_references_at (flex : ∀ t, PathTurn S F active out ori t)
    (hx : MaxWord S F X) (hz : out X (Fin.last d) = 0)
    (t : Fin (d+1)) (r : Bool) :
    ∃ Y, MaxWord S F Y ∧ active Y = active X ∧
      (∀ s, t ≤ s → out Y s = 0) ∧ branchBit out ori t Y = r := by
  suffices ∃ Z, MaxWord S F Z ∧ active Z = active X ∧ (∀ s, t ≤ s → out Z s = 0) by
    obtain ⟨Z,hz,ez,h0⟩ := this
    obtain ⟨Y,hy,ey,keep,hb⟩ := (flex t).choose hz (h0 t le_rfl) r
    exact ⟨Y,hy,ey.trans ez,fun s hs => (keep s hs).trans (h0 s hs),hb⟩
  generalize he : d - t.val = n
  induction n generalizing t with
  | zero =>
    refine ⟨X,hx,rfl,fun s hs => ?_⟩
    rwa [show s = Fin.last d by apply Fin.ext; simp; omega]
  | succ n ih =>
    let u : Fin (d+1) := ⟨t.val + 1, by omega⟩
    obtain ⟨Z,hz,ez,h0⟩ := ih u (by dsimp [u]; omega)
    obtain ⟨Y,hy,ey,keep,hb⟩ := (flex u).choose hz (h0 u le_rfl) false
    refine ⟨Y,hy,ey.trans ez,fun s hs => ?_⟩
    by_cases hus : u ≤ s
    · exact (keep s hus).trans (h0 s hus)
    have hst : s = t := by simp only [Fin.le_def, u] at hus; omega
    subst s
    simpa [branchBit,u] using hb

omit [IsStrictOrderedRing 𝕂] in
/-- Prices that are functions of active words preserve all maximizers
above any surviving maximizing lift. -/
theorem same_fiber_step (hx : MaxWord S F X) (hx' : MaxWord S H X)
    (hy : MaxWord S F Y) (ey : active Y = active X)
    (step : ∀ Z ∈ S, H Z = F Z + G (active Z)) :
    MaxWord S H Y := by
  have he := le_antisymm (hx.2 Y hy.1) (hy.2 X hx.1)
  exact ⟨hy.1,fun Z hz => (hx'.2 Z hz).trans (by rw [step X hx.1, step Y hy.1, he, ey])⟩

variable {P : Fin (d+1) → Finset (Fin m)} {b : Word (d+1)} {a : Prices 𝕂 (d+1)}
  {K : Word m → 𝕂}

/-- Transport the opposite orientations to the new maximizing family,
project to the bottom exposure, and apply exchange there. Arbitrarily
many new maximizing words may appear in the step. -/
theorem path_flexibility_step
    (flex : ∀ t, PathTurn S F active out ori t)
    (hx : MaxWord S F X) (hx' : MaxWord S H X) (hz : out X (Fin.last d) = 0)
    (step : ∀ Z ∈ S, H Z = F Z + G (active Z))
    (hf : FiberMax S H expose (withFees K P b a))
    (read : ∀ Z ∈ S, ∀ t, siteBit P b (expose Z) t = out Z t)
    (child : ∀ Z ∈ S, expose Z i = ori Z)
    (h : Exchange (S.image expose) K) (hp : P 0 = {i,j})
    (path : ∀ t, i ∈ P t ∧ j ∈ P t)
    (ha : ∀ t, 0 ≤ a t) (pos : 0 < a 0)
    (hy : MaxWord (S.image expose) (withFees K P b a) Y)
    (zero : siteBit P b Y 0 = 0) :
    Turn (S.image expose) (withFees K P b a) Y i j := by
  refine path_flexibility h hp path ha pos ?_ hy zero
  intro r
  obtain ⟨Z,hz,ez,h0,hr⟩ := path_references_at flex hx hz 0 r
  have tight := same_fiber_step hx hx' hz ez step
  refine ⟨_, (hf.tight tight).1, ?_, ?_⟩
  · rw [child _ hz.1]
    simpa [branchBit] using hr
  · exact fun t _ => (read _ hz.1 t).trans (h0 t (Fin.zero_le _))

/-- The initial and final top witness needed above follows already from
one initial witness in a surviving active fiber. -/
theorem surviving_lift {U : Word m} {old new : Word m → 𝕂}
    (ho : FiberMax S F active old) (hn : FiberMax S H active new)
    (step : ∀ Z ∈ S, H Z = F Z + G (active Z))
    (hu : MaxWord (S.image active) old U) (hu' : MaxWord (S.image active) new U) :
    ∃ Z, MaxWord S F Z ∧ MaxWord S H Z ∧ active Z = U := by
  obtain ⟨Z,hz,rfl,_⟩ := ho.lift hu
  obtain ⟨Y,hy,ey,_⟩ := hn.lift hu'
  refine ⟨Z,hz,⟨hz.1,fun W hw => (hy.2 W hw).trans ?_⟩,rfl⟩
  rw [step _ hy.1, step _ hz.1, ey]
  exact add_le_add_left (hz.2 Y hy.1) _

/-- If the active word stays tight and any selected top bit has a
neutral turn, a common top-zero lift exists before and after the step. -/
theorem surviving_zero {U : Word m} {old : Word m → 𝕂} {w : Prices 𝕂 m} {τ : 𝕂} {u : Fin m}
    (ho : FiberMax S F active old)
    (step : ∀ Z ∈ S, H Z = F Z + τ * pay w (active Z))
    (hu : MaxWord (S.image active) old U)
    (hu' : MaxWord (S.image active) (motion old w τ) U)
    (neutral : U u = true → ∃ v, Turn (S.image active) old U u v ∧
      rate w U u + rate w U v = 0) :
    ∃ Z, MaxWord S F Z ∧ MaxWord S H Z ∧ active Z u = false := by
  have hn : FiberMax S H active (motion old w τ) := by
    constructor
    · intro Z hz
      rw [step _ hz, motion]
      exact add_le_add_left (ho.bound Z hz) _
    · intro V hv
      obtain ⟨Z,hz,ez,hval⟩ := ho.attained V hv
      exact ⟨Z,hz,ez,by rw [step _ hz, motion, ez, hval]⟩
  have witness : ∃ V, MaxWord (S.image active) old V ∧
      MaxWord (S.image active) (motion old w τ) V ∧ V u = false := by
    cases h : U u with
    | false => exact ⟨U,hu,hu',h⟩
    | true =>
      obtain ⟨v,ht,hr⟩ := neutral h
      exact ⟨_,ht.2,(neutral_turn hu ht hr hu').2,by simp [flip,h]⟩
  obtain ⟨V,hv,hv',ez⟩ := witness
  obtain ⟨Z,hz,hz',eq⟩ := surviving_lift ho hn (G := fun V => τ * pay w V) step hv hv'
  exact ⟨Z,hz,hz',by rw [eq, ez]⟩

/-- Path flexibility over a full linear price movement. The turn and
rate assumptions concern only the active table at the initial instant.
The terminal valuation is the one before the path fees are added. -/
theorem path_flexibility_motion
    {U : Word m} {old : Word m → 𝕂} {w : Prices 𝕂 m} {τ : 𝕂} {u : Fin m}
    (flex : ∀ t, PathTurn S F active out ori t)
    (ho : FiberMax S F active old)
    (step : ∀ Z ∈ S, H Z = F Z + τ * pay w (active Z))
    (hu : MaxWord (S.image active) old U)
    (hu' : MaxWord (S.image active) (motion old w τ) U)
    (neutral : U u = true → ∃ v, Turn (S.image active) old U u v ∧
      rate w U u + rate w U v = 0)
    (top : ∀ Z ∈ S, active Z u = false → out Z (Fin.last d) = 0)
    (hf : FiberMax S H expose (withFees K P b a))
    (read : ∀ Z ∈ S, ∀ t, siteBit P b (expose Z) t = out Z t)
    (child : ∀ Z ∈ S, expose Z i = ori Z)
    (h : Exchange (S.image expose) K) (hp : P 0 = {i,j})
    (path : ∀ t, i ∈ P t ∧ j ∈ P t)
    (ha : ∀ t, 0 ≤ a t) (pos : 0 < a 0)
    (hy : MaxWord (S.image expose) (withFees K P b a) Y)
    (zero : siteBit P b Y 0 = 0) :
    Turn (S.image expose) (withFees K P b a) Y i j := by
  obtain ⟨Z,hz,hz',ez⟩ := surviving_zero ho step hu hu' neutral
  exact path_flexibility_step (G := fun V => τ * pay w V)
    flex hz hz' (top Z hz.1 ez) step hf read child h hp path ha pos hy zero

end TriangleFree.Dual

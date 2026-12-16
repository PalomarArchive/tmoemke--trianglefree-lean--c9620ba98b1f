-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnsRates
public import TriangleFree.DualRows

@[expose] public section

/-!
The derivative of the bound and the obstruction to an unbounded price
step. Reversal pairs the ordinary real ports. Marks and unused arguments
can be fixed points, where the ordinary price derivative is zero. Frozen
charges contribute only a constant to the bound and are omitted.
-/
namespace TriangleFree.Search
open Dual

structure Sweep (𝕂 : Type*) [Field 𝕂] (n m k : ℕ) where
  wires : Wires n m
  slot : Port n m → Option (Fin k)
  ordinary : Port n m → 𝕂
  skew : ∀ p, ordinary (wires.rev p) = -ordinary p
  fee : Prices 𝕂 k
  speed : Prices 𝕂 k

namespace Sweep
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {n m k : ℕ} (B : Sweep 𝕂 n m k) {X Y : Assignment n m}
  {S : Domain n m} {F : Table n m 𝕂}

def prices (v : Fin n) : Prices 𝕂 m := fun i =>
  B.ordinary (v,i) + ∑ c, if B.slot (v,i) = some c then B.speed c else 0

def count (X : Assignment n m) (c : Fin k) : 𝕂 :=
  ∑ p : Port n m, if B.slot p = some c then asScalar (X p.1 p.2) else 0

def plain (X : Assignment n m) : 𝕂 :=
  ∑ p : Port n m, B.ordinary p * asScalar (X p.1 p.2)

def slope (X : Assignment n m) : 𝕂 :=
  (∑ v, pay (B.prices v) (X v)) - ∑ c, B.speed c

def charge (t : 𝕂) (c : Fin k) : 𝕂 := B.fee c + t * B.speed c

def bound (F : Table n m 𝕂) (X : Assignment n m) (t : 𝕂) : 𝕂 :=
  (∑ v, motion (F v) (B.prices v) t (X v)) - ∑ c, B.charge t c

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem bound_affine (F : Table n m 𝕂) (X : Assignment n m) (t : 𝕂) :
    B.bound F X t = B.bound F X 0 + t * B.slope X := by
  simp [bound, motion, charge, slope, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem slope_eq (X : Assignment n m) :
    B.slope X = B.plain X + ∑ c, B.speed c * (B.count X c - 1) := by
  have he : ∑ v, pay (B.prices v) (X v) =
      B.plain X + ∑ c, B.speed c * B.count X c := by
    change ∑ v, ∑ i, B.prices v i * asScalar (X v i) = _
    rw [← Fintype.sum_prod_type (f := fun p : Port n m => B.prices p.1 p.2 * asScalar (X p.1 p.2))]
    simp only [prices, Prod.mk.eta, add_mul, Finset.sum_add_distrib, plain, count,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp [ite_mul, mul_ite]
  simp only [slope, he, mul_sub, mul_one, Finset.sum_sub_distrib, add_sub_assoc]

private theorem cancel (f : Port n m → 𝕂)
    (anti : ∀ p, f p + f (B.wires.rev p) = 0) : ∑ p, f p = 0 := by
  refine Finset.sum_ninvolution B.wires.rev (fun p => anti p) ?_
    (fun _ => Finset.mem_univ _) B.wires.inv
  intro p h he
  have hz := anti p
  rw [he] at hz
  exact h (by linarith)

def BalancedPlain (X : Assignment n m) : Prop :=
  ∀ p, B.ordinary p = 0 ∨ X p.1 p.2 = X (B.wires.rev p).1 (B.wires.rev p).2

theorem plain_zero (h : B.BalancedPlain X) : B.plain X = 0 := by
  apply B.cancel
  intro p
  rw [B.skew]
  rcases h p with he | he <;> simp [he]

/-- At the root we name the end whose bit is one. All other disagreements
on ordinary wires have derivative zero. -/
def PlainRoot (X : Assignment n m) : Prop :=
  ∃ r, X r.1 r.2 = true ∧ X (B.wires.rev r).1 (B.wires.rev r).2 = false ∧
    B.ordinary r = -1 ∧ ∀ p, p ≠ r → p ≠ B.wires.rev r →
      B.ordinary p = 0 ∨ X p.1 p.2 = X (B.wires.rev p).1 (B.wires.rev p).2

theorem plain_root (h : B.PlainRoot X) : B.plain X = -1 := by
  obtain ⟨r,hr,hr',hp,other⟩ := h
  have ne : B.wires.rev r ≠ r := by
    intro he
    rw [he, hr] at hr'
    contradiction
  let f (p : Port n m) := B.ordinary p * asScalar (X p.1 p.2) + (if p = r then 1 else 0)
  have he : ∑ p, f p = 0 := by
    apply B.cancel
    intro p
    by_cases h : p = r
    · subst p
      simp [f,hr,hr',hp,ne,asScalar]
    by_cases h' : p = B.wires.rev r
    · subst p
      simp [f,hr,hr',hp,ne,asScalar,B.wires.inv r]
    have hn : B.wires.rev p ≠ r := fun e => h' (by rw [← e,B.wires.inv p])
    rcases other p h h' with eq | eq <;> simp [f,h,hn,B.skew,eq]
  simp [f, Finset.sum_add_distrib] at he
  unfold plain
  linarith

/-- A root is an ordinary wire or a center with every real mark zero.
Both cases allow fixed targets of derivative zero. -/
def Root (X : Assignment n m) : Prop :=
  (B.PlainRoot X ∧ ∀ c, B.speed c = 0 ∨ B.count X c = 1) ∨
  (B.BalancedPlain X ∧ ∃ c, B.speed c = 1 ∧ B.count X c = 0 ∧
    ∀ q, q ≠ c → B.speed q = 0 ∨ B.count X q = 1)

theorem slope_root (h : B.Root X) : B.slope X = -1 := by
  rw [B.slope_eq]
  rcases h with ⟨hp,hm⟩ | ⟨hp,c,hc,hz,hm⟩
  · rw [B.plain_root hp, Finset.sum_eq_zero, add_zero]
    intro c _
    rcases hm c with e | e <;> simp [e]
  rw [B.plain_zero hp, Finset.sum_eq_single c]
  · simp [hc,hz]
  · intro q _ hn
    rcases hm q hn with e | e <;> simp [e]
  · simp

/-- A feasible original assignment projects to locally feasible words
agreeing on ordinary wires and covering each active center at least once. -/
def Shadow (S : Domain n m) (Y : Assignment n m) : Prop :=
  (∀ v, Y v ∈ S v) ∧ B.BalancedPlain Y ∧ ∀ c, 1 ≤ B.count Y c

theorem slope_shadow (h : B.Shadow S Y) (up : ∀ c, 0 ≤ B.speed c) : 0 ≤ B.slope Y := by
  rw [B.slope_eq, B.plain_zero h.2.1, zero_add]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (up c) (sub_nonneg.mpr (h.2.2 c))

def Tight (S : Domain n m) (F : Table n m 𝕂) (X : Assignment n m) (t : 𝕂) : Prop :=
  ∀ v, MaxWord (S v) (motion (F v) (B.prices v) t) (X v)

theorem bound_le {t : 𝕂} (ht : B.Tight S F X t) (hy : ∀ v, Y v ∈ S v) :
    B.bound F Y t ≤ B.bound F X t :=
  sub_le_sub (Finset.sum_le_sum fun v _ => (ht v).2 _ (hy v)) le_rfl

def Vanishes (t : 𝕂) : Prop := ∃ c, B.speed c < 0 ∧ B.charge t c = 0

def Starts : Prop :=
  (∀ c, 0 ≤ B.fee c) ∧ ∀ c, B.speed c < 0 → 0 < B.fee c

theorem fee_cap (hs : B.Starts) (down : ∃ c, B.speed c < 0) :
    ∃ t, 0 < t ∧ (∀ s, 0 ≤ s → s ≤ t → ∀ c, 0 ≤ B.charge s c) ∧ B.Vanishes t := by
  let A := Finset.univ.filter fun c => B.speed c < 0
  let stop (c : Fin k) := B.fee c / (-B.speed c)
  obtain ⟨q,hq⟩ := down
  obtain ⟨c,hc,minc⟩ := A.exists_min_image stop
    ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩
  have neg := (Finset.mem_filter.mp hc).2
  refine ⟨stop c, div_pos (hs.2 c neg) (neg_pos.mpr neg), ?_, c, neg, ?_⟩
  · intro s hs0 hst j
    by_cases hj : B.speed j < 0
    · have hle := hst.trans (minc j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
      unfold charge
      linarith [(le_div_iff₀ (neg_pos.mpr hj)).mp hle]
    exact add_nonneg (hs.1 j) (mul_nonneg hs0 (le_of_not_gt hj))
  · have eq : stop c * (-B.speed c) = B.fee c :=
      div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    unfold charge
    linarith

/-- With no decreasing charge a projected feasible word bounds the step
directly. The root word loses one unit per unit time and the projected
feasible word cannot lose anything. -/
theorem finite_cap (hs : B.Starts) (hr : B.Root X) (hy : B.Shadow S Y)
    (hx : ∀ v, MaxWord (S v) (F v) (X v)) :
    ∃ t, 0 < t ∧ (∀ s, 0 ≤ s → s ≤ t → ∀ c, 0 ≤ B.charge s c) ∧
      (B.Tight S F X t → B.Vanishes t) := by
  by_cases down : ∃ c, B.speed c < 0
  · obtain ⟨t,ht,hn,hv⟩ := B.fee_cap hs down
    exact ⟨t,ht,hn,fun _ => hv⟩
  have up (c) : 0 ≤ B.speed c := le_of_not_gt fun h => down ⟨c,h⟩
  have h0 : B.Tight S F X 0 := by
    intro v
    simpa [MaxWord,motion] using hx v
  let t := B.bound F X 0 - B.bound F Y 0 + 1
  have ht : 0 < t := by unfold t; linarith [B.bound_le h0 hy.1]
  refine ⟨t,ht,fun s hs0 _ c => add_nonneg (hs.1 c) (mul_nonneg hs0 (up c)),?_⟩
  intro tight
  have bound := B.bound_le tight hy.1
  rw [B.bound_affine, B.bound_affine F X, B.slope_root hr] at bound
  have gain := mul_nonneg ht.le (B.slope_shadow hy up)
  unfold t at bound gain
  exfalso
  linarith

def NewTurn (S : Domain n m) (F : Table n m 𝕂) (X : Assignment n m) (t : 𝕂) : Prop :=
  ∃ v i j, Turn (S v) (motion (F v) (B.prices v) t) (X v) i j ∧
    ¬ Turn (S v) (F v) (X v) i j ∧
    0 < rate (B.prices v) (X v) i + rate (B.prices v) (X v) j

def Safe (S : Domain n m) (F : Table n m 𝕂) (X : Assignment n m) : Prop :=
  ∀ v i j, Turn (S v) (F v) (X v) i j →
    rate (B.prices v) (X v) i + rate (B.prices v) (X v) j ≤ 0

def Neutral (S : Domain n m) (F : Table n m 𝕂) (X : Assignment n m)
    (v : Fin n) (i : Fin m) : Prop :=
  X v i = true → ∃ j, Turn (S v) (F v) (X v) i j ∧
    rate (B.prices v) (X v) i + rate (B.prices v) (X v) j = 0

/-- All conclusions of a single simultaneous price movement. The charge
event and the turn event need not be mutually exclusive. -/
structure Segment (S : Domain n m) (F : Table n m 𝕂) (X : Assignment n m) (t : 𝕂) : Prop where
  positive : 0 < t
  prices : ∀ s, 0 ≤ s → s ≤ t → ∀ c, 0 ≤ B.charge s c
  noEarlier : ∀ s, 0 ≤ s → s < t → ¬ B.Vanishes s
  keep : ∀ s, 0 ≤ s → s ≤ t → B.Tight S F X s
  interior : ∀ s, 0 < s → s < t → ∀ v Z,
    MaxWord (S v) (motion (F v) (B.prices v) s) Z ↔
      MaxWord (S v) (F v) Z ∧ pay (B.prices v) Z = pay (B.prices v) (X v)
  witness : ∀ s, 0 ≤ s → s ≤ t → ∀ v i, B.Neutral S F X v i →
    ∃ Z, MaxWord (S v) (motion (F v) (B.prices v) s) Z ∧ Z i = false
  descent : ∀ s, B.bound F X s = B.bound F X 0 - s
  event : B.Vanishes t ∨ B.NewTurn S F X t

/-- Simultaneous first event, including zero witnesses at the endpoint.
Taking the minimum with the cap itself also handles an empty index set. -/
theorem first_event (hs : B.Starts) (hr : B.Root X) (hy : B.Shadow S Y)
    (h : ∀ v, Exchange (S v) (F v)) (hx : ∀ v, MaxWord (S v) (F v) (X v))
    (safe : B.Safe S F X) : ∃ t, B.Segment S F X t := by
  obtain ⟨cap,hcap,hprice,hend⟩ := B.finite_cap hs hr hy hx
  choose stop pos le keep inside event using
    fun v => first_price_event (h v) (hx v) (safe v) hcap
  let A := insert cap (Finset.univ.image stop)
  have hc : cap ∈ A := Finset.mem_insert_self _ _
  let t := A.min' ⟨cap,hc⟩
  have ht : t ∈ A := A.min'_mem _
  have lecap : t ≤ cap := A.min'_le _ hc
  have leall (v) : t ≤ stop v :=
    A.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem stop (Finset.mem_univ _)))
  have htight (s) (hz : 0 ≤ s) (hst : s ≤ t) : B.Tight S F X s :=
    fun v => keep v s hz (hst.trans (leall v))
  have cases : t = cap ∨ ∃ v, stop v = t := by simpa [A] using ht
  have hpos : 0 < t := by
    rcases cases with eq | ⟨v,eq⟩
    · rwa [eq]
    · rw [← eq]; exact pos v
  refine ⟨t,hpos,fun s hz hst => hprice s hz (hst.trans lecap),?_,htight,?_,?_,?_,?_⟩
  · rintro s _ hst ⟨c,hc,he⟩
    have nonneg := hprice t hpos.le lecap c
    unfold charge at he nonneg
    linarith [mul_lt_mul_of_neg_right hst hc]
  · exact fun s hz hst v => inside v s hz (hst.trans_le (leall v))
  · exact fun s hz hst v _ hn => zero_witness (hx v) hn (htight s hz hst v)
  · intro s
    rw [B.bound_affine, B.slope_root hr]
    ring
  · by_cases eq : t = cap
    · left; rw [eq]; exact hend (htight cap hcap.le eq.ge)
    obtain ⟨v,ev⟩ := cases.resolve_left eq
    obtain ⟨i,j,turn,old,hrate⟩ := (event v).resolve_left (fun ec => eq (ev.symm.trans ec))
    rw [ev] at turn
    exact Or.inr ⟨v,i,j,turn,old,hrate⟩

end Sweep
end TriangleFree.Search

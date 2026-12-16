-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Hit
public import TriangleFree.TurnsStep

@[expose] public section

/-!
The ordinary price step before any contraction. The two ends of the
root both have rate one. Elsewhere only inputs and their mates have
nonzero rates. When both searches are clear, the first price event
strictly increases the set of inputs.
-/
namespace TriangleFree.Search
open Dual
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]

namespace Network
variable {P : Type*} {N : Network P} {p q : P}

theorem input_bad (hp : ¬ N.ok p) : N.Input p ↔ N.Root p := by
  refine ⟨?_,fun h => .start h⟩
  intro hi
  cases hi with
  | start h => exact h
  | step _ _ h => exact (hp ((N.paired _).mpr h)).elim

theorem root_mate (N : Network P) (p : P) : N.Root (N.mate p) ↔ N.Root p := by
  have he : N.mate p = N.root ↔ p = N.mate N.root :=
    ⟨fun e => by rw [← e,N.inv p],fun e => by rw [e,N.inv N.root]⟩
  simp only [Root,he,N.inv.injective.eq_iff,or_comm]

theorem exclusive (clear : ¬ N.Collision) (h : N.ok p) (hi : N.Input p) :
    ¬ N.Input (N.mate p) := by
  intro hm
  cases hi with
  | start hr => exact hr.bad h
  | step hx e _ =>
    rw [N.inv] at hm
    exact clear ⟨_,_,hx,hm,e⟩

theorem output (clear : ¬ N.Collision) (miss : ¬ N.Hit) (hp : N.Input p) (e : N.edge p q) :
    N.ok q ∧ ¬ N.Input q ∧ N.Input (N.mate q) := by
  have hn : ¬ N.Input q := fun h => clear ⟨p,q,hp,h,e⟩
  have ok : N.ok q := by
    by_contra hb
    exact miss ⟨p,q,hp,e,hb,fun h => hn (.start h)⟩
  exact ⟨ok,hn,.step hp e ok⟩

noncomputable def slope (𝕂 : Type*) [Field 𝕂] (N : Network P) (p : P) : 𝕂 := by
  classical
  exact if N.Input p then 1 else if N.Input (N.mate p) then -1 else 0

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem slope_input (h : N.Input p) : N.slope 𝕂 p = 1 := by simp [slope,h]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem slope_bad (h : ¬ N.ok p) (hn : ¬ N.Root p) : N.slope 𝕂 p = 0 := by
  have hi := mt (input_bad h).mp hn
  have hm := mt (input_bad (mt (N.paired p).mp h)).mp (mt (N.root_mate p).mp hn)
  simp [slope,hi,hm]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem slope_pair (clear : ¬ N.Collision) (hp : N.ok p) :
    N.slope 𝕂 (N.mate p) = -N.slope 𝕂 p := by
  by_cases hi : N.Input p
  · simp [slope,hi,exclusive clear hp hi,N.inv p]
  by_cases hm : N.Input (N.mate p) <;> simp [slope,hi,hm,N.inv p]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem slope_turn (clear : ¬ N.Collision) (miss : ¬ N.Hit)
    (hp : N.Input p) (e : N.edge p q) : N.slope 𝕂 p + N.slope 𝕂 q = 0 := by
  obtain ⟨_,hn,hm⟩ := output clear miss hp e
  simp [slope,hp,hn,hm]

theorem slope_nonpos (hn : ¬ N.Input p) : N.slope 𝕂 p ≤ 0 := by
  classical
  by_cases hm : N.Input (N.mate p) <;> simp [slope,hn,hm]

theorem slope_safe (clear : ¬ N.Collision) (miss : ¬ N.Hit) (e : N.edge p q) :
    N.slope 𝕂 p + N.slope 𝕂 q ≤ 0 := by
  by_cases hp : N.Input p
  · exact (slope_turn clear miss hp e).le
  by_cases hq : N.Input q
  · rw [add_comm]
    exact (slope_turn clear miss hq (N.sym e)).le
  exact add_nonpos (slope_nonpos hp) (slope_nonpos hq)

end Network

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {F G : Table n m 𝕂}
  {A Y : Assignment n m} {r : Port n m} {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
private theorem sign_differs {X Y : Word m} {i j : Fin m} (h : X i ≠ Y j) :
    (directionSign Y j : 𝕂) = -directionSign X i := by
  cases hx : X i <;> cases hy : Y j <;> simp_all [directionSign]

noncomputable def ordinarySweep (clear : ¬ (network W S F A r bad).Collision) :
    Sweep 𝕂 n m 0 where
  wires := W
  slot := fun _ => none
  ordinary := fun p => (network W S F A r bad).slope 𝕂 p * directionSign (A p.1) p.2
  fee := Fin.elim0
  speed := Fin.elim0
  skew := by
    intro p
    let N := network W S F A r bad
    change N.slope 𝕂 (N.mate p) * directionSign (A (W.rev p).1) (W.rev p).2 =
      -(N.slope 𝕂 p * directionSign (A p.1) p.2)
    by_cases ok : N.ok p
    · have eq : A p.1 p.2 = A (W.rev p).1 (W.rev p).2 := ok
      rw [Network.slope_pair clear ok]
      simp only [directionSign,eq,neg_mul,N]
    have hm := mt (N.paired p).mp ok
    by_cases root : N.Root p
    · have hi : N.Input p := .start root
      have hi' : N.Input (N.mate p) := .start ((N.root_mate p).mpr root)
      have ne : A p.1 p.2 ≠ A (W.rev p).1 (W.rev p).2 := ok
      rw [Network.slope_input hi, Network.slope_input hi', sign_differs ne, mul_neg]
    rw [Network.slope_bad ok root, Network.slope_bad hm (mt (N.root_mate p).mp root)]
    simp

omit [IsStrictOrderedRing 𝕂] in
private theorem ordinary_rate (clear : ¬ (network W S F A r bad).Collision)
    (v : Fin n) (i : Fin m) :
    rate ((ordinarySweep clear).prices v) (A v) i =
      (network W S F A r bad).slope 𝕂 (v,i) := by
  cases he : A v i <;> simp [rate,Sweep.prices,ordinarySweep,directionSign,he]

omit [IsStrictOrderedRing 𝕂] in
private theorem ordinary_root (clear : ¬ (network W S F A r bad).Collision) :
    (ordinarySweep clear).Root A := by
  let N := network W S F A r bad
  have pick : ∃ p, N.Root p ∧ A p.1 p.2 = true := by
    cases hr : A r.1 r.2 with
    | true => exact ⟨r,.inl rfl,hr⟩
    | false =>
      rw [hr] at bad
      exact ⟨W.rev r,.inr rfl,by simpa using bad⟩
  obtain ⟨p,hp,hon⟩ := pick
  have off : A (W.rev p).1 (W.rev p).2 = false := by
    have ne : A p.1 p.2 ≠ A (W.rev p).1 (W.rev p).2 := hp.bad
    simpa [hon] using ne
  refine Or.inl ⟨⟨p,hon,off,?_,?_⟩,fun c => Fin.elim0 c⟩
  · have inp : N.Input p := .start hp
    change N.slope 𝕂 p * directionSign (A p.1) p.2 = -1
    rw [Network.slope_input inp]
    simp [directionSign,hon]
  intro q hq hq'
  by_cases ok : N.ok q
  · exact Or.inr ok
  have hn : ¬ N.Root q := by
    change q ≠ W.rev p at hq'
    change p = r ∨ p = W.rev r at hp
    change ¬ (q = r ∨ q = W.rev r)
    rcases hp with rfl | rfl
    · exact not_or.mpr ⟨hq,hq'⟩
    rw [W.inv r] at hq'
    exact not_or.mpr ⟨hq',hq⟩
  left
  change N.slope 𝕂 q * directionSign (A q.1) q.2 = 0
  rw [Network.slope_bad ok hn,zero_mul]

omit [IsStrictOrderedRing 𝕂] in
private theorem keep_input (clear : ¬ (network W S F A r bad).Collision)
    (miss : ¬ (network W S F A r bad).Hit)
    (hx : ∀ v, MaxWord (S v) (F v) (A v))
    {t : 𝕂} (ht : (ordinarySweep clear).Tight S F A t)
    (p : Port n m) (hp : (network W S F A r bad).Input p) :
    (network W S (fun v => motion (F v) ((ordinarySweep clear).prices v) t) A r bad).Input p := by
  induction hp with
  | start h => exact .start h
  | @step p q hp edge ok ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨u,j⟩ := q
    obtain ⟨eq,hij⟩ := edge
    change v = u at eq
    subst u
    have hr : rate ((ordinarySweep clear).prices v) (A v) i +
        rate ((ordinarySweep clear).prices v) (A v) j = 0 := by
      rw [ordinary_rate,ordinary_rate]
      exact Network.slope_turn clear miss hp ⟨rfl,hij⟩
    exact .step ih (q := (v,j)) ⟨rfl,neutral_turn (hx v) hij hr (ht v)⟩ ok

private theorem gain_input
    (keep : ∀ q, (network W S F A r bad).Input q → (network W S G A r bad).Input q)
    (clear : ¬ (network W S G A r bad).Collision)
    (miss : ¬ (network W S G A r bad).Hit)
    {p q : Port n m} (edge : (network W S G A r bad).edge p q)
    (gain : 0 < (network W S F A r bad).slope 𝕂 p + (network W S F A r bad).slope 𝕂 q) :
    ∃ z, (network W S G A r bad).Input z ∧ ¬ (network W S F A r bad).Input z := by
  let M := network W S F A r bad
  let N := network W S G A r bad
  have aux (a b : Port n m) (e : N.edge a b) (hi : M.Input a)
      (g : 0 < M.slope 𝕂 a + M.slope 𝕂 b) :
      ∃ z, N.Input z ∧ ¬ M.Input z := by
    obtain ⟨_,hn,hm⟩ := Network.output clear miss (keep a hi) e
    refine ⟨W.rev b,hm,?_⟩
    intro hp
    have hn' : ¬ M.Input b := fun h => hn (keep b h)
    change M.Input (M.mate b) at hp
    simp [Network.slope,hi,hn',hp] at g
  by_cases hp : M.Input p
  · exact aux p q edge hp gain
  by_cases hq : M.Input q
  · exact aux q p (N.sym edge) hq (by rw [add_comm]; exact gain)
  exact (gain.not_ge (add_nonpos (Network.slope_nonpos hp) (Network.slope_nonpos hq))).elim

/-- For an ordinary system, a clear unsuccessful search admits a price
change preserving every current word and every reached input. It either
exposes a collision or hit or adds at least one new input. -/
theorem advance (feas : Feasible W S Y) (h : ∀ v, Exchange (S v) (F v))
    (hx : ∀ v, MaxWord (S v) (F v) (A v))
    (clear : ¬ (network W S F A r bad).Collision)
    (miss : ¬ (network W S F A r bad).Hit) :
    ∃ p : Fin n → Prices 𝕂 m,
      (∀ q : Port n m, p (W.rev q).1 (W.rev q).2 = -p q.1 q.2) ∧
      (∀ v, MaxWord (S v) (adjust (F v) (p v)) (A v)) ∧
      (∀ q, (network W S F A r bad).Input q →
        (network W S (fun v => adjust (F v) (p v)) A r bad).Input q) ∧
      ((network W S (fun v => adjust (F v) (p v)) A r bad).Collision ∨
       (network W S (fun v => adjust (F v) (p v)) A r bad).Hit ∨
       ∃ q, (network W S (fun v => adjust (F v) (p v)) A r bad).Input q ∧
         ¬ (network W S F A r bad).Input q) := by
  let B := ordinarySweep clear
  have starts : B.Starts := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have sh : B.Shadow S Y := ⟨feas.1,fun p => Or.inr (feas.2 p),fun c => Fin.elim0 c⟩
  have safe : B.Safe S F A := by
    intro v i j ht
    unfold B
    rw [ordinary_rate,ordinary_rate]
    exact Network.slope_safe clear miss ⟨rfl,ht⟩
  obtain ⟨t,seg⟩ := B.first_event starts (ordinary_root clear) sh h hx safe
  have ht := seg.keep t seg.positive.le le_rfl
  let p (v : Fin n) : Prices 𝕂 m := fun i => t * B.prices v i
  have eq (v) : adjust (F v) (p v) = motion (F v) (B.prices v) t := by
    funext X
    simp [adjust,pay,motion,p,Finset.mul_sum,mul_assoc]
  refine ⟨p,?_,?_⟩
  · intro q
    have anti : B.ordinary (W.rev q) = -B.ordinary q := B.skew q
    simp [p,Sweep.prices,anti]
  simp only [eq]
  have keep := keep_input clear miss hx ht
  refine ⟨ht,keep,?_⟩
  apply or_iff_not_imp_left.mpr
  intro nc
  apply or_iff_not_imp_left.mpr
  intro nh
  have noFee : ¬ B.Vanishes t := fun ⟨c,_⟩ => Fin.elim0 c
  obtain ⟨v,i,j,hij,_,gain⟩ := seg.event.resolve_left noFee
  unfold B at gain
  rw [ordinary_rate,ordinary_rate] at gain
  exact gain_input keep nc nh (p := (v,i)) (q := (v,j)) ⟨rfl,hij⟩ gain

end TriangleFree.Search

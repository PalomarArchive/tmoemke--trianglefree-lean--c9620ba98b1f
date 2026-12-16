-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnsRates

@[expose] public section

/-!
The local price motion for exposing roots. We work on the exterior
table with all fees included. The table has exchange by hypothesis.
The witnesses below are words on the exterior. No claim about the
hidden children is needed for the price argument.
-/

namespace TriangleFree.Restore

variable {m : ℕ}

structure Roots (m : ℕ) where
  S : Finset (Word m)
  X : Word m
  roots : Finset (Fin m)
  u : Fin m
  root : u ∈ roots
  first : X u = true → ∀ i ∈ roots, X i = true

namespace Roots

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable (R : Roots m) {F G : Word m → 𝕂} {i j : Fin m}

structure Good (F : Word m → 𝕂) : Prop where
  exchange : Exchange R.S F
  best : MaxWord R.S F R.X
  zero : ∀ i ∈ R.roots, ∃ Y, MaxWord R.S F Y ∧ Y i = false

abbrev Edge (F : Word m → 𝕂) := Turn R.S F R.X

noncomputable def neg (F : Word m → 𝕂) : Finset (Fin m) := by
  classical
  exact if R.X R.u then Finset.univ.filter (R.Edge F R.u) else {R.u}

noncomputable def pos (F : Word m → 𝕂) : Finset (Fin m) := by
  classical
  exact R.roots.filter fun i => R.X i = true ∧ i ∉ R.neg F ∧
    ∀ j, R.Edge F i j → j ∈ R.neg F

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem mem_neg (hu : R.X R.u = true) : i ∈ R.neg F ↔ R.Edge F R.u i := by
  classical
  simp [neg, hu]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem mem_pos : i ∈ R.pos F ↔ i ∈ R.roots ∧ R.X i = true ∧
    i ∉ R.neg F ∧ ∀ j, R.Edge F i j → j ∈ R.neg F := by
  classical
  simp [pos]

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem u_pos (hu : R.X R.u = true) : R.u ∈ R.pos F :=
  R.mem_pos.mpr ⟨R.root,hu,fun h => ((R.mem_neg hu).mp h).1 rfl,
    fun _ e => (R.mem_neg hu).mpr e⟩

noncomputable def slope (F : Word m → 𝕂) : Prices 𝕂 m :=
  fun i => if i ∈ R.neg F then -1 else if i ∈ R.pos F then 1 else 0

noncomputable def price (F : Word m → 𝕂) : Prices 𝕂 m :=
  fun i => R.slope F i * directionSign R.X i

omit [IsStrictOrderedRing 𝕂] in
theorem signed_rate (F : Word m → 𝕂) (i : Fin m) :
    rate (R.price F) R.X i = R.slope F i := by
  cases h : R.X i <;> simp [rate, price, directionSign, h]

omit [IsStrictOrderedRing 𝕂] in
theorem slope_pos (hp : i ∈ R.pos F) : R.slope F i = 1 := by
  simp [slope, hp, (R.mem_pos.mp hp).2.2.1]

omit [IsStrictOrderedRing 𝕂] in
theorem slope_neg (hn : i ∈ R.neg F) : R.slope F i = -1 := by
  simp [slope, hn]

omit [IsStrictOrderedRing 𝕂] in
theorem pos_neighbor (hp : i ∈ R.pos F) (e : R.Edge F i j) :
    R.slope F i + R.slope F j = 0 := by
  rw [R.slope_pos hp, R.slope_neg ((R.mem_pos.mp hp).2.2.2 _ e), add_neg_cancel]

theorem nonpos (e : R.Edge F i j) :
    rate (R.price F) R.X i + rate (R.price F) R.X j ≤ 0 := by
  rw [signed_rate, signed_rate]
  by_cases hi : i ∈ R.pos F
  · exact (R.pos_neighbor hi e).le
  by_cases hj : j ∈ R.pos F
  · rw [add_comm]
    exact (R.pos_neighbor hj (turn_symm e)).le
  simp only [slope, hi, hj, ite_false]
  split <;> split <;> norm_num

omit [IsStrictOrderedRing 𝕂] in
/-- A selected neutral root keeps a neutral partner outside the
negative set. This will prevent it from becoming positive later
while the negative set stays fixed. -/
theorem neutral_pair (hi : i ∈ R.roots) (on : R.X i = true)
    (hn : i ∉ R.neg F) (hp : i ∉ R.pos F) :
    ∃ j, R.Edge F i j ∧ j ∉ R.neg F ∧ R.slope F i + R.slope F j = 0 := by
  have someJ : ∃ j, R.Edge F i j ∧ j ∉ R.neg F := by
    by_contra h
    exact hp (R.mem_pos.mpr ⟨hi,on,hn,fun j e => by_contra fun a => h ⟨j,e,a⟩⟩)
  obtain ⟨j,e,out⟩ := someJ
  have no : j ∉ R.pos F := fun h => hn ((R.mem_pos.mp h).2.2.2 _ (turn_symm e))
  exact ⟨j,e,out,by simp [slope, hn, hp, out, no]⟩

theorem neutral (good : R.Good F) (hi : i ∈ R.roots) (on : R.X i = true) :
    ∃ j, R.Edge F i j ∧ rate (R.price F) R.X i + rate (R.price F) R.X j = 0 := by
  simp only [signed_rate]
  by_cases hn : i ∈ R.neg F
  · cases h : R.X R.u with
    | false =>
      have he : i = R.u := by simpa [neg,h] using hn
      simp [he, h] at on
    | true =>
      have e := (R.mem_neg h).mp hn
      exact ⟨R.u,turn_symm e,(add_comm _ _).trans (R.pos_neighbor (R.u_pos h) e)⟩
  by_cases hp : i ∈ R.pos F
  · obtain ⟨Y,hy,off⟩ := good.zero i hi
    obtain ⟨j,_,e,_⟩ := tight_exchange good.exchange good.best hy
      (show R.X i ≠ Y i by simp [on,off])
    exact ⟨j,e,R.pos_neighbor hp e⟩
  obtain ⟨j,e,_,hz⟩ := R.neutral_pair hi on hn hp
  exact ⟨j,e,hz⟩


/-- Lexicographic progress at an event before any fee vanishes. -/
theorem advance (keep : ∀ i j, R.Edge F i j →
      R.slope F i + R.slope F j = 0 → R.Edge G i j)
    (e : R.Edge G i j) (gain : 0 < rate (R.price F) R.X i + rate (R.price F) R.X j) :
    R.neg F ⊂ R.neg G ∨ (R.neg F = R.neg G ∧ R.pos G ⊂ R.pos F) := by
  have grow : R.neg F ⊆ R.neg G := by
    intro k hk
    cases hu : R.X R.u with
    | false => simpa [neg,hu] using hk
    | true =>
      have edge := (R.mem_neg hu).mp hk
      exact (R.mem_neg hu).mpr (keep _ _ edge (R.pos_neighbor (R.u_pos hu) edge))
  by_cases eq : R.neg F = R.neg G
  · have shrink : R.pos G ⊆ R.pos F := by
      intro k hk
      obtain ⟨root,on,out,all⟩ := R.mem_pos.mp hk
      rw [← eq] at out all
      by_contra hp
      obtain ⟨l,edge,no,neutral⟩ := R.neutral_pair root on out hp
      exact no (all l (keep _ _ edge neutral))
    refine Or.inr ⟨eq,shrink,fun rev => ?_⟩
    have ep := Finset.Subset.antisymm rev shrink
    have h := R.nonpos e
    simp only [signed_rate, slope, eq, ep] at gain h
    exact gain.not_ge h
  · exact Or.inl ⟨grow,fun rev => eq (Finset.Subset.antisymm grow rev)⟩

omit [IsStrictOrderedRing 𝕂] in
theorem u_price (F : Word m → 𝕂) : R.price F R.u = -1 := by
  cases h : R.X R.u with
  | false =>
    have hn : R.u ∈ R.neg F := by simp [neg,h]
    simp [price, R.slope_neg hn, directionSign, h]
  | true => simp [price, R.slope_pos (R.u_pos h), directionSign, h]

omit [IsStrictOrderedRing 𝕂] in
theorem unselected (hi : i ∈ R.roots) (off : R.X i = false) (ne : i ≠ R.u) :
    R.price F i = 0 := by
  have hu : R.X R.u = false := by
    cases e : R.X R.u
    · rfl
    · simp [R.first e i hi] at off
  have no : i ∉ R.pos F := fun h => by simp [(R.mem_pos.mp h).2.1] at off
  simp [price, slope, no, neg, hu, ne]

def wages (a p : Prices 𝕂 m) (t : 𝕂) : Prices 𝕂 m := fun i => a i + t * p i

def Positive (a : Prices 𝕂 m) : Prop := ∀ i ∈ R.roots, 0 < a i

theorem cap (F : Word m → 𝕂) {a : Prices 𝕂 m} (ha : R.Positive a) :
    ∃ b : 𝕂, 0 < b ∧ (∀ s, 0 ≤ s → s < b → R.Positive (wages a (R.price F) s)) ∧
      (∀ i ∈ R.roots, 0 ≤ wages a (R.price F) b i) ∧
      (∃ i ∈ R.roots, wages a (R.price F) b i = 0) := by
  let p := R.price F
  let desc := R.roots.filter fun i => p i < 0
  let cost := fun i => a i / (-p i)
  have hn : R.u ∈ desc := Finset.mem_filter.mpr ⟨R.root,by simp [p, u_price]⟩
  obtain ⟨k,hk,least⟩ := desc.exists_min_image cost ⟨R.u,hn⟩
  obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hk
  have pos : 0 < cost k := div_pos (ha k hr) (neg_pos.mpr hd)
  have bound (i) (hi : i ∈ R.roots) (h : p i < 0) : cost k * (-p i) ≤ a i :=
    (le_div_iff₀ (neg_pos.mpr h)).mp (least i (Finset.mem_filter.mpr ⟨hi,h⟩))
  refine ⟨cost k,pos,?_,?_,k,hr,?_⟩
  · intro s hs lt i hi
    change 0 < a i + s * p i
    rcases lt_or_ge (p i) 0 with h | h
    · linarith [bound i hi h, mul_lt_mul_of_pos_right lt (neg_pos.mpr h)]
    exact add_pos_of_pos_of_nonneg (ha i hi) (mul_nonneg hs h)
  · intro i hi
    change 0 ≤ a i + cost k * p i
    rcases lt_or_ge (p i) 0 with h | h
    · linarith [bound i hi h]
    exact add_nonneg (ha i hi).le (mul_nonneg pos.le h)
  · have eq : cost k * (-p k) = a k := div_mul_cancel₀ _ (neg_pos.mpr hd).ne'
    change a k + cost k * p k = 0
    linarith


/-- A linear segment carries the actual witnesses, on the whole
closed interval. All fees stay positive except possibly at its end. -/
structure Segment (F : Word m → 𝕂) (a : Prices 𝕂 m) (t : 𝕂) : Prop where
  length : 0 < t
  along : ∀ s, 0 ≤ s → s ≤ t → R.Good (motion F (R.price F) s)
  inside : ∀ s, 0 ≤ s → s < t → R.Positive (wages a (R.price F) s)

/-- A finite sequence of segments up to and including the last one. -/
inductive Route : (Word m → 𝕂) → Prices 𝕂 m → (Word m → 𝕂) → Prices 𝕂 m → Prop
  | last {F a t} : R.Segment F a t →
      Route F a (motion F (R.price F) t) (wages a (R.price F) t)
  | more {F a t G b} : R.Segment F a t →
      Route (motion F (R.price F) t) (wages a (R.price F) t) G b → Route F a G b

def EndPoint (G : Word m → 𝕂) (b : Prices 𝕂 m) : Prop :=
  R.Good G ∧ (∀ i ∈ R.roots, 0 ≤ b i) ∧ (∃ i ∈ R.roots, b i = 0) ∧
    ∀ i ∈ R.roots, b i = 0 → R.X i = false → i = R.u

/-- Move until the first zero fee. Among the roots exposed at once
at most one has output zero in X. Throughout this finite motion X
stays maximizing and every root has a zero witness. -/
theorem expose {F : Word m → 𝕂} {a : Prices 𝕂 m} (good : R.Good F) (ha : R.Positive a) :
    ∃ G b, R.Route F a G b ∧ R.EndPoint G b := by
  obtain ⟨cap,hcap,strict,nonneg,hit⟩ := R.cap F ha
  obtain ⟨t,ht,le,best,_,event⟩ := first_price_event good.exchange good.best
    (p := R.price F) (fun _ _ => R.nonpos) hcap
  have seg : R.Segment F a t := by
    refine ⟨ht,?_,fun s hs lt => strict s hs (lt.trans_le le)⟩
    intro s hs hst
    exact ⟨exchange_motion good.exchange _ _,best s hs hst,
      fun i hi => zero_witness good.best (R.neutral good hi) (best s hs hst)⟩
  rcases le.eq_or_lt with he | lt
  · subst t
    refine ⟨_,_,.last seg,seg.along cap ht.le le_rfl,nonneg,hit,?_⟩
    intro k hk van off
    by_contra ne
    have eq := R.unselected (F := F) hk off ne
    simp [wages, eq] at van
    exact (ha _ hk).ne' van
  · have now := seg.along t ht.le le_rfl
    obtain ⟨i,j,e,_,gain⟩ := event.resolve_left lt.ne
    have adv := R.advance (fun k l h hz => neutral_turn good.best h
      (by rw [signed_rate, signed_rate]; exact hz) now.best) e gain
    obtain ⟨G,b,path,done⟩ := expose now (strict t ht.le lt)
    exact ⟨G,b,.more seg path,done⟩
termination_by (m - (R.neg F).card, (R.pos F).card)
decreasing_by
  rcases adv with h | h
  · have less := Finset.card_lt_card h
    have lim : (R.neg (motion F (R.price F) t)).card ≤ m := by
      simpa using Finset.card_le_univ (R.neg (motion F (R.price F) t))
    exact Prod.Lex.left _ _ (by omega)
  · rw [h.1]
    exact Prod.Lex.right _ (Finset.card_lt_card h.2)

end Roots
end TriangleFree.Restore

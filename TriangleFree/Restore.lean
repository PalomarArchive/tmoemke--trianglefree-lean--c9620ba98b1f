-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RestoreCycle

@[expose] public section

/-!
Preserving earlier choices when we expand a forest at one real gate.
The order on the sites refines the order on the expansion steps. The
auxiliary order of exposure need not respect either of these orders.

The inputs to the nested induction are the projection to certified cuts,
the forest incidence relation and a one-step exposure property. Exposure
by itself gives no control over prescriptions at the remaining sites.
-/

namespace TriangleFree.Restore

variable {m n : ℕ}

structure Forest (m n : ℕ) where
  /-- All terminal maximizers at a fixed terminal exterior. -/
  words : Finset (Word m)
  layer : Fin n → ℕ
  ordered : Monotone layer
  mark : Word m → Word n
  orientation : Word m → Word n
  /-- A witness to the existence of an auxiliary state with the indicated
  exposed sites and the indicated maximizing word. -/
  witness : Finset (Fin n) → Word m → Prop

namespace Forest

variable (F : Forest m n)

/-- Mark and first child bit together determine the pair of child bits. -/
def view (X : Word m) (i : Fin n) : Bool × Bool := (F.mark X i, F.orientation X i)

def Same (D : Finset (Fin n)) (X Y : Word m) : Prop :=
  ∀ i ∈ D, F.view X i = F.view Y i

def Before (k : ℕ) (X Y : Word m) : Prop :=
  ∀ i : Fin n, i.val < k → F.view X i = F.view Y i

/-- Agreement on every completed expansion step. We may visit the
sites of the current step in any fixed order. -/
def Earlier (t : ℕ) (X Y : Word m) : Prop :=
  ∀ i, F.layer i < t → F.view X i = F.view Y i

theorem prior_index {i j : Fin n} (h : F.layer j < F.layer i) : j.val < i.val :=
  show j < i from lt_of_not_ge fun le => h.not_ge (F.ordered le)

theorem earlier_of_before {X Y : Word m} {i : Fin n} (before : F.Before i.val X Y) :
    F.Earlier (F.layer i) X Y :=
  fun j hj => before j (F.prior_index hj)

/-- Each output is fixed on the terminal exterior or read from the
children at a single site expanded in a strictly earlier step. -/
def Incidence : Prop := ∀ i, (∃ b, ∀ X ∈ F.words, F.mark X i = b) ∨
    ∃ j, F.layer j < F.layer i ∧ ∃ f : Bool × Bool → Bool,
      ∀ X ∈ F.words, F.mark X i = f (F.view X j)

/-- At most one selected site in each expansion step up to and
including the whole step of p. -/
def SingleTo (p : Fin n) (X : Word m) : Prop :=
  ∀ i, F.layer i ≤ F.layer p → F.mark X i = true →
    ∀ j, F.layer j = F.layer i → F.mark X j = true → j = i

/-- Projection from terminal lifts to the table just before the
contraction creating i. Occurrences elsewhere on the cycle are held
fixed. The other occurrences at this gate are assigned to distinct
sites from i in the same step. -/
structure Projection (i : Fin n) where
  d : ℕ
  k : ℕ
  cut : Cut d k
  cert : cut.Certified
  gen : cut.Generic
  lift : Word m → Word d
  p : Fin k
  letter : ∀ X ∈ F.words, cut.left (lift X) p = F.orientation X i
  bit : ∀ X ∈ F.words, cut.mark (lift X) p = F.mark X i
  value : ∀ X ∈ F.words, ∀ Y ∈ F.words, F.Earlier (F.layer i) X Y →
    cut.SameValue (lift X) (lift Y)
  other : ∀ q, q ≠ p →
    (∀ X ∈ F.words, ∀ Y ∈ F.words, cut.left (lift X) q = cut.left (lift Y) q ∧
        cut.right (lift X) q = cut.right (lift Y) q) ∨
    ∃ j, j ≠ i ∧ F.layer j = F.layer i ∧ ∀ X ∈ F.words,
        cut.mark (lift X) q = F.mark X j

/-- At the selected site neither lift has to prescribe the children
of any other visit in the same step. -/
theorem selected (P : ∀ i, F.Projection i)
    {X Y : Word m} (hx : X ∈ F.words) (hy : Y ∈ F.words)
    {i : Fin n} (before : F.Earlier (F.layer i) X Y) (single : F.SingleTo i X)
    (hi : F.mark X i = true) : F.orientation X i = F.orientation Y i := by
  let c := P i
  rw [← c.letter X hx, ← c.letter Y hy]
  refine (c.cut.rigid c.cert c.gen (c.value X hx Y hy before)
    ((c.bit X hx).trans hi) ?_).1
  intro q hq
  rcases c.other q hq with h | ⟨j,hj,hij,h⟩
  · exact Or.inr (h X hx Y hy)
  · left
    rw [h X hx]
    cases e : F.mark X j
    · rfl
    · exact (hj (single i le_rfl hi j hij e)).elim

theorem determined (inc : F.Incidence)
    {X Y : Word m} (hx : X ∈ F.words) (hy : Y ∈ F.words)
    {i : Fin n} (before : F.Before i.val X Y) (r : Fin n)
    (hr : F.layer r ≤ F.layer i) : F.mark X r = F.mark Y r := by
  rcases inc r with ⟨b,h⟩ | ⟨j,hj,f,h⟩
  · exact (h X hx).trans (h Y hy).symm
  · have lt : j < i := lt_of_not_ge fun h' => (not_le_of_gt (lt_of_lt_of_le hj hr)) (F.ordered h')
    rw [h X hx, h Y hy, before j lt]

theorem single_before (inc : F.Incidence)
    {X Y : Word m} (hx : X ∈ F.words) (hy : Y ∈ F.words)
    {i p : Fin n} (before : F.Before i.val X Y)
    (single : F.SingleTo p X) (hip : i ≤ p) : F.SingleTo i Y := by
  intro r hr hm s hs hn
  rw [← F.determined inc hx hy before r hr] at hm
  rw [← F.determined inc hx hy before s (hs.le.trans hr)] at hn
  exact single r (hr.trans (F.ordered hip)) hm s hs hn

/-- Agreement on D determines the current exterior. Thus we include all
terminal maximizers on the same exterior as the auxiliary witness. -/
def Ready (D : Finset (Fin n)) (X : Word m) : Prop :=
  X ∈ F.words ∧ ∃ W, F.witness D W ∧ F.Same D W X

theorem ready_of_same {D : Finset (Fin n)} {X Y : Word m} (hx : F.Ready D X)
    (hy : Y ∈ F.words) (h : F.Same D X Y) : F.Ready D Y := by
  obtain ⟨_,W,hw,ha⟩ := hx
  exact ⟨hy,W,hw,fun i hi => (ha i hi).trans (h i hi)⟩

/-- One step exposes a nonempty batch. If it contains a zero, this is
the only zero in the batch and the opposite lift need only agree on D. -/
def Exposure : Prop :=
  ∀ D X, F.Ready D X → (∃ i : Fin n, i ∉ D) →
    ∃ E, D ⊂ E ∧ F.Ready E X ∧
      ∀ i ∈ E, i ∉ D → F.mark X i = false →
        (∀ j ∈ E, j ∉ D → F.mark X j = false → j = i) ∧
        ∃ Y, F.Ready E Y ∧ F.Same D X Y ∧ F.orientation X i ≠ F.orientation Y i

/-- The extra requirement in this conclusion is agreement on every
site preceding the target in expansion order. -/
def Free (D : Finset (Fin n)) : Prop :=
  ∀ X, F.Ready D X → ∀ p, p ∉ D → F.mark X p = false → F.SingleTo p X →
    ∃ Y, F.Ready D Y ∧ F.Same D X Y ∧ F.Before p.val X Y ∧
      F.mark Y p = false ∧ F.orientation X p ≠ F.orientation Y p

theorem before_add {X Y : Word m} {i : Fin n} (before : F.Before i.val X Y)
    (hi : F.view X i = F.view Y i) : F.Before (i.val + 1) X Y := by
  intro r hr
  by_cases h : r = i
  · simpa only [h]
  · have ne : r.val ≠ i.val := mt Fin.ext h
    exact before r (by omega)

/-- Restore the first k prescriptions one by one, using freedom of the
sites outside E. All of E remains fixed to the new lift Y. -/
theorem realign (inc : F.Incidence) (P : ∀ i, F.Projection i)
    {D E : Finset (Fin n)} (sub : D ⊆ E) (freeE : F.Free E)
    {X Y : Word m} (hx : X ∈ F.words) (hy : F.Ready E Y)
    (agree : F.Same D X Y) {p : Fin n} (single : F.SingleTo p X)
    (unique : ∀ j ∈ E, j ∉ D → F.mark X j = false → j = p)
    (k : ℕ) (hk : k ≤ p.val) :
    ∃ Z, F.Ready E Z ∧ F.Same E Y Z ∧ F.Before k X Z := by
  induction k with
  | zero => exact ⟨Y,hy,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have hip : i < p := hk
    obtain ⟨Z,hz,stay,before⟩ := ih (by omega)
    have mark := F.determined inc hx hz.1 (i := i) before i le_rfl
    by_cases h : F.orientation X i = F.orientation Z i
    · exact ⟨Z,hz,stay,F.before_add (i := i) before (Prod.ext mark h)⟩
    have zero : F.mark X i = false := by
      cases hi : F.mark X i
      · rfl
      · have si : F.SingleTo i X := fun r hr =>
          single r (hr.trans (F.ordered hip.le))
        exact (h (F.selected P hx hz.1 (F.earlier_of_before before) si hi)).elim
    have outside : i ∉ E := by
      intro he
      by_cases hd : i ∈ D
      · exact h (congrArg Prod.snd ((agree i hd).trans (stay i (sub hd))))
      · exact hip.ne (unique i he hd zero)
    have si := F.single_before inc hx hz.1 (i := i) before single hip.le
    obtain ⟨W,hw,still,prev,off,opp⟩ := freeE Z hz i outside (mark.symm.trans zero) si
    have equal : F.orientation X i = F.orientation W i := by
      cases a : F.orientation X i <;> cases b : F.orientation Z i <;>
        cases c : F.orientation W i <;> simp [a,b,c] at h opp ⊢
    refine ⟨W,hw,fun j hj => (stay j hj).trans (still j hj), ?_⟩
    exact F.before_add (i := i) (fun j hj => (before j hj).trans (prev j hj))
      (Prod.ext (zero.trans off.symm) equal)

/-- The nested induction. The outside induction counts remaining
sites. The inside induction in realign follows the expansion order,
which may be unrelated to the order in which roots were removed. -/
theorem free (inc : F.Incidence) (P : ∀ i, F.Projection i)
    (ex : F.Exposure) (D : Finset (Fin n)) : F.Free D := by
  suffices ∀ b : ℕ, ∀ A : Finset (Fin n), n - A.card ≤ b → F.Free A from
    this _ D le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro A hb X hx p hp zero single
    obtain ⟨E,sub,he,one⟩ := ex A X hx ⟨p,hp⟩
    have lt := Finset.card_lt_card sub
    have le : E.card ≤ n := by simpa using Finset.card_le_univ E
    have freeE := ih (n-E.card) (by omega) E le_rfl
    by_cases hpe : p ∈ E
    · obtain ⟨unique,Y,hy,agree,opp⟩ := one p hpe hp zero
      obtain ⟨Z,hz,stay,before⟩ :=
        F.realign inc P sub.1 freeE hx.1 hy agree single unique p.val le_rfl
      have same : F.Same A X Z := fun j hj => (agree j hj).trans (stay j (sub.1 hj))
      have kept : F.orientation Y p = F.orientation Z p := congrArg Prod.snd (stay p hpe)
      have mark := F.determined inc hx.1 hz.1 (i := p) before p le_rfl
      exact ⟨Z,F.ready_of_same hx hz.1 same,same,before,mark.symm.trans zero,
        fun h => opp (h.trans kept.symm)⟩
    · obtain ⟨Y,hy,agree,before,off,opp⟩ := freeE X he p hpe zero single
      have same : F.Same A X Y := fun j hj => agree j (sub.1 hj)
      exact ⟨Y,F.ready_of_same hx hy.1 same,same,before,off,opp⟩

/-- A proposed expansion specifies both child bits (in view
coordinates). Only a selected site needs a witness orienting it.
This witness is constrained by strictly earlier layers. The output
bits and singleton tests refer only to already prescribed prefixes. -/
structure Plan (target : Fin n → Bool × Bool) : Prop where
  valid : ∀ i : Fin n, ∀ X ∈ F.words,
    (∀ j : Fin n, j.val < i.val → F.view X j = target j) →
    F.SingleTo i X ∧ F.mark X i = (target i).1
  chosen : ∀ i : Fin n, (target i).1 = true → ∃ Y ∈ F.words,
    (∀ j : Fin n, F.layer j < F.layer i → F.view Y j = target j) ∧
    F.orientation Y i = (target i).2

/-- All prescriptions in a legal expansion plan at this gate are
simultaneously realized by one terminal maximizer. -/
theorem restore (inc : F.Incidence) (P : ∀ i, F.Projection i)
    (ex : F.Exposure) {X : Word m} (start : F.Ready ∅ X)
    {target : Fin n → Bool × Bool} (plan : F.Plan target) :
    ∃ Z ∈ F.words, F.view Z = target := by
  have move := F.free inc P ex ∅
  have step (k : ℕ) (hk : k ≤ n) : ∃ Y, F.Ready ∅ Y ∧
      ∀ j : Fin n, j.val < k → F.view Y j = target j := by
    induction k with
    | zero => exact ⟨X,start,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨Y,hy,prev⟩ := ih (by omega)
      obtain ⟨single,mark⟩ := plan.valid i Y hy.1 prev
      have one : ∃ Z, F.Ready ∅ Z ∧ F.Before k Y Z ∧ F.view Z i = target i := by
        by_cases hit : F.orientation Y i = (target i).2
        · exact ⟨Y,hy,fun _ _ => rfl,Prod.ext mark hit⟩
        cases e : (target i).1
        · obtain ⟨Z,hz,_,before,off,opp⟩ := move Y hy i (by simp) (mark.trans e) single
          have h : F.orientation Z i = (target i).2 := by
            cases a : F.orientation Y i <;> cases b : F.orientation Z i <;>
              cases c : (target i).2 <;> simp [a,b,c] at hit opp ⊢
          exact ⟨Z,hz,before,Prod.ext (off.trans e.symm) h⟩
        · obtain ⟨W,hw,first,got⟩ := plan.chosen i e
          have before : F.Earlier (F.layer i) Y W :=
            fun j hj => (prev j (F.prior_index hj)).trans (first j hj).symm
          exact (hit ((F.selected P hy.1 hw before single (mark.trans e)).trans got)).elim
      obtain ⟨Z,hz,before,now⟩ := one
      refine ⟨Z,hz,?_⟩
      intro j hj
      by_cases ji : j = i
      · simpa only [ji]
      · have ne : j.val ≠ k := fun he => ji (Fin.ext he)
        have lt : j.val < k := by omega
        exact (before j lt).symm.trans (prev j lt)
  obtain ⟨Z,hz,all⟩ := step n le_rfl
  exact ⟨Z,hz.1,funext fun j => all j j.isLt⟩

end Forest
end TriangleFree.Restore

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RestoreLocal
public import TriangleFree.RestoreBackwards

@[expose] public section

/-!
Expanding a whole cycle. All arguments of real sites are measured in
reference coordinates. At each absorbed center the reference selects
one of its two consumed marks. If it has an inherited selected mark,
both consumed marks must now be zero. Every other absorbed center must
select one consumed mark. The construction works with arbitrarily many
visits to the same gate.
-/

namespace TriangleFree.Restore

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m n k : ℕ}

namespace Forest

variable (F : Forest m n)

theorem same_layer (inc : F.Incidence) {X Y : Word m}
    (hx : X ∈ F.words) (hy : Y ∈ F.words)
    {t : ℕ} (prev : F.Earlier t X Y) (i : Fin n) (hi : F.layer i ≤ t) :
    F.mark X i = F.mark Y i := by
  rcases inc i with ⟨b,h⟩ | ⟨j,hj,f,h⟩
  · exact (h X hx).trans (h Y hy).symm
  · rw [h X hx,h Y hy,prev j (lt_of_lt_of_le hj hi)]

/-- Input to a single expansion. The map visit locates the sites of
this gate in the global cycle. It has no significance outside layer t.
The selected site may occur anywhere in the layer. -/
structure Batch (t : ℕ) (visit : Fin n → Fin k) (p : Fin k)
    (b : Bool) (X : Word m) : Prop where
  start : F.Ready ∅ X
  single : ∀ i, F.layer i = t → F.SingleTo i X
  output : ∀ i, F.layer i = t → F.mark X i = decide (visit i = p)
  chosen : ∀ i, F.layer i = t → visit i = p → F.orientation X i = b

/-- Realize all prescribed left bits at the visits of this gate. -/
theorem expand_gate (inc : F.Incidence) (P : ∀ i, F.Projection i)
    (tables : F.LocalTables 𝕂) {X : Word m} {t : ℕ} {visit : Fin n → Fin k}
    {p : Fin k} {b : Bool} (batch : F.Batch t visit p b X)
    (u : ℕ → Bool) (fixed : u p.val = b) :
    ∃ Y, F.Ready ∅ Y ∧ F.Earlier t X Y ∧
      ∀ i, F.layer i = t → F.view Y i = (decide (visit i = p),u (visit i).val) := by
  have move := F.free inc P (F.local_exposure tables) ∅
  have run (a : ℕ) (ha : a ≤ n) : ∃ Y, F.Ready ∅ Y ∧ F.Earlier t X Y ∧
      ∀ i : Fin n, i.val < a → F.layer i = t → F.orientation Y i = u (visit i).val := by
    induction a with
    | zero =>
      exact ⟨X,batch.start,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ a ih =>
      let i : Fin n := ⟨a,ha⟩
      obtain ⟨Y,hy,prev,done⟩ := ih (by omega)
      have next : ∃ Z, F.Ready ∅ Z ∧ F.Earlier t X Z ∧ F.Before i.val Y Z ∧
          (F.layer i = t → F.orientation Z i = u (visit i).val) := by
        by_cases hit : F.layer i = t → F.orientation Y i = u (visit i).val
        · exact ⟨Y,hy,prev,fun _ _ => rfl,hit⟩
        have eq : F.layer i = t := by_contra fun h => hit fun e => (h e).elim
        have different : F.orientation Y i ≠ u (visit i).val := fun e => hit fun _ => e
        have marks := F.same_layer inc batch.start.1 hy.1 prev
        have out := batch.output i eq
        by_cases hp : visit i = p
        · have before : F.Earlier (F.layer i) X Y := by rwa [eq]
          have on : F.mark X i = true := by simp [out,hp]
          have keep := F.selected P batch.start.1 hy.1 before (batch.single i eq) on
          exact (different (by rw [← keep,batch.chosen i eq hp,hp,fixed])).elim
        have zero : F.mark Y i = false := by rw [← marks i eq.le,out]; simp [hp]
        have single : F.SingleTo i Y := by
          intro r hr hm s hs hn
          rw [← marks r (hr.trans eq.le)] at hm
          rw [← marks s (hs.le.trans (hr.trans eq.le))] at hn
          exact batch.single i eq r hr hm s hs hn
        obtain ⟨Z,hz,_,before,_,opp⟩ := move Y hy i (by simp) zero single
        have same : F.Earlier t X Z := by
          intro j hj
          have lt : j < i := lt_of_not_ge fun h => hj.not_ge (eq.ge.trans (F.ordered h))
          exact (prev j hj).trans (before j lt)
        refine ⟨Z,hz,same,before,fun _ => ?_⟩
        cases e : F.orientation Y i <;> cases f : F.orientation Z i <;>
          cases g : u (visit i).val <;> simp [e,f,g] at different opp ⊢
      obtain ⟨Z,hz,same,before,got⟩ := next
      refine ⟨Z,hz,same,?_⟩
      intro j hj eq
      by_cases ji : j = i
      · subst j
        exact got eq
      have ne : j.val ≠ a := fun e => ji (Fin.ext e)
      have lt : j.val < a := by omega
      exact (congrArg Prod.snd (before j lt)).symm.trans (done j lt eq)
  obtain ⟨Y,hy,prev,all⟩ := run n le_rfl
  refine ⟨Y,hy,prev,fun i hi => Prod.ext ?_ (all i i.isLt hi)⟩
  exact (F.same_layer inc batch.start.1 hy.1 prev i hi.le).symm.trans (batch.output i hi)

end Forest


/-- The right bit of visit i is the left bit of the next visit.
The closing wire has opposite reference bits. -/
structure Passage (p : Fin k) (b : Bool) (u : ℕ → Bool) : Prop where
  fixed : u p.val = b
  opposite : u (p.val+1) = !b
  other : ∀ i : Fin k, i ≠ p → u (i.val+1) = u i.val
  closing : u k = !(u 0)

theorem propagate_bits (p : Fin k) (b : Bool) : ∃ u, Passage p b u := by
  refine ⟨fun r => if r ≤ p.val then b else !b,by simp,by simp,?_,?_⟩
  · intro i hi
    have ne : i.val ≠ p.val := mt Fin.ext hi
    split <;> split <;> first | rfl | omega
  · simp [Nat.not_le.mpr p.isLt]

/-- At each absorbed center first is true when the left consumed
mark was selected in the reference. Return the actual child bits. -/
def consumed (first : Word k) (u : ℕ → Bool) (i : Fin k) : Bool × Bool :=
  (first i != u i.val, (!first i) != u (i.val+1))

def CentersOk (centers : Finset (Fin k)) (first : Word k) (p : Fin k)
    (u : ℕ → Bool) : Prop :=
  ∀ i ∈ centers, (i = p → consumed first u i = (false,false)) ∧
    (i ≠ p → (consumed first u i).1 ≠ (consumed first u i).2)

theorem centers_ok {p : Fin k} {b : Bool} {u : ℕ → Bool} (walk : Passage p b u)
    {centers : Finset (Fin k)} {first : Word k} (inherited : p ∈ centers → first p = b) :
    CentersOk centers first p u := by
  intro i hi
  constructor
  · intro eq
    subst i
    simp [consumed,walk.fixed,walk.opposite,inherited hi]
  · intro ne
    cases a : first i <;> cases c : u i.val <;> simp [consumed,walk.other i ne,a,c]

theorem passage_bit {p : Fin k} {b : Bool} {u : ℕ → Bool} (walk : Passage p b u)
    (i : Fin k) : (u i.val != u (i.val+1)) = decide (i = p) := by
  by_cases eq : i = p
  · simp [eq,walk.fixed,walk.opposite]
  · simp [eq,walk.other i eq]

/-- The same propagated cycle realizes all real and absorbed passages.
Each real gate retains one terminal maximizer ready for the next step.
The fixed bit b is supplied by the selected real gate or by the
reference at the center carrying the selected inherited mark. -/
theorem expand_cycle {d : ℕ} {sizes counts : Fin d → ℕ}
    (F : ∀ v, Forest (sizes v) (counts v))
    (inc : ∀ v, (F v).Incidence)
    (P : ∀ v i, (F v).Projection i)
    (tables : ∀ v, (F v).LocalTables 𝕂)
    (t : ℕ) (visit : ∀ v, Fin (counts v) → Fin k) (p : Fin k) (b : Bool)
    (centers : Finset (Fin k)) (first : Word k) (inherited : p ∈ centers → first p = b)
    (X : ∀ v, Word (sizes v))
    (data : ∀ v, (F v).Batch t (visit v) p b (X v)) :
    ∃ (u : ℕ → Bool) (Y : ∀ v, Word (sizes v)), Passage p b u ∧
      CentersOk centers first p u ∧
      ∀ v, (F v).Ready ∅ (Y v) ∧ (F v).Earlier t (X v) (Y v) ∧
        ∀ i, (F v).layer i = t →
          (F v).view (Y v) i =
            ((u (visit v i).val != u ((visit v i).val+1)),u (visit v i).val) := by
  obtain ⟨u,walk⟩ := propagate_bits p b
  choose Y ok using fun v =>
    (F v).expand_gate (inc v) (P v) (tables v) (data v) u walk.fixed
  refine ⟨u,Y,walk,centers_ok walk inherited,fun v => ⟨(ok v).1,(ok v).2.1,?_⟩⟩
  intro i hi
  rw [passage_bit walk]
  exact (ok v).2.2 i hi

end TriangleFree.Restore

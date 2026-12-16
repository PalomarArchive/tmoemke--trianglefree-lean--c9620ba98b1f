-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ZeroTransport

@[expose] public section

/-!
Switch the real and center occurrences in an ordered sequence of disjoint
turns. The real subsequences are ordered at each gate. At a center, any
turn moves the unique selection, so the suffix had to leave that
selection untouched.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {N : Network (Port n m ⊕ Port n m)}
    {T : Finset (Port n m ⊕ Port n m)}

def realSlice (T : Finset (Port n m ⊕ Port n m)) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => Sum.inl (v,i) ∈ T

@[simp] theorem mem_realSlice (v : Fin n) (i : Fin m) :
    i ∈ realSlice T v ↔ Sum.inl (v,i) ∈ T := by simp [realSlice]

theorem real_ordered (ord : N.Ordered T) (link : N.edge = X.turn) (v : Fin n) :
    OrderedTurns (X.S v) (X.current v) (X.A v) (realSlice T v) := by
  induction ord with
  | nil => simpa [realSlice] using
      (OrderedTurns.nil (S := X.S v) (F := X.current v) (X := X.A v))
  | @cons p q U hp hq e no _ ih =>
    rw [link] at e no
    cases p <;> cases q
    · rename_i p q
      obtain ⟨a,i⟩ := p
      obtain ⟨b,j⟩ := q
      obtain ⟨eq,turn⟩ := e
      change a = b at eq
      subst b
      by_cases h : v = a
      · subst v
        rw [show realSlice (insert (.inl (a,i)) (insert (.inl (a,j)) U)) a =
            insert i (insert j (realSlice U a)) by ext; simp]
        exact .cons i j (by simpa using hp) (by simpa using hq) turn
          (fun k hk other => no (.inl (a,k)) ((mem_realSlice a k).mp hk) ⟨rfl,other⟩) ih
      rw [show realSlice (insert (.inl (a,i)) (insert (.inl (a,j)) U)) v = realSlice U v
        by ext; simp [h]]
      exact ih
    · exact False.elim e
    · exact False.elim e
    · rename_i p q
      rw [show realSlice (insert (.inr p) (insert (.inr q) U)) v = realSlice U v
        by ext; simp]
      exact ih

def centerSwitch (T : Finset (Port n m ⊕ Port n m)) (p : Port n m) : Bool :=
  if Sum.inr p ∈ T then !(X.c p) else X.c p

private theorem center_pair {g : Finset (Port n m)} {p q : Port n m}
    (hp : Sum.inr p ∉ T) (_hq : Sum.inr q ∉ T) (pg : p ∈ g) (qg : q ∈ g)
    (sel : X.c p = true) (off : X.c q = false)
    (ih : ∃! a, a ∈ g ∧ X.centerSwitch T a = true) :
    ∃! a, a ∈ g ∧ X.centerSwitch (insert (.inr p) (insert (.inr q) T)) a = true := by
  refine ⟨q,⟨qg,by simp [centerSwitch,off]⟩,?_⟩
  rintro a ⟨ha,yes⟩
  by_contra nq
  have np : a ≠ p := by
    rintro rfl
    simp [centerSwitch,sel] at yes
  apply np
  apply ih.unique
  · exact ⟨ha,by simpa [centerSwitch,np,nq] using yes⟩
  · exact ⟨pg,by simp [centerSwitch,hp,sel]⟩

theorem center_ordered (ord : N.Ordered T) (link : N.edge = X.turn)
    (g) (hg : g ∈ X.L.groups) : ∃! a, a ∈ g ∧ X.centerSwitch T a = true := by
  induction ord with
  | nil => simpa [centerSwitch] using X.now.single g hg
  | @cons p q U hp hq e no _ ih =>
    rw [link] at e
    cases p <;> cases q
    · simpa [centerSwitch] using ih
    · exact False.elim e
    · exact False.elim e
    · rename_i p q
      obtain ⟨h,hh,ph,qh,ne⟩ := e
      change X.c p ≠ X.c q at ne
      by_cases eq : h = g
      · subst h
        rcases (by decide : ∀ a b : Bool, a ≠ b → (a = true ∧ b = false) ∨
          (b = true ∧ a = false)) _ _ ne with yes | yes
        · exact X.center_pair hp hq ph qh yes.1 yes.2 ih
        rw [Finset.insert_comm]
        exact X.center_pair hq hp qh ph yes.1 yes.2 ih
      have sep := Finset.disjoint_left.mp (X.L.apart _ hh _ hg eq)
      have same (a) (ha : a ∈ g) : X.centerSwitch (insert (.inr p) (insert (.inr q) U)) a =
          X.centerSwitch U a := by
        have np : a ≠ p := fun e => sep ph (e ▸ ha)
        have nq : a ≠ q := fun e => sep qh (e ▸ ha)
        simp [centerSwitch,np,nq]
      obtain ⟨a,⟨ha,sel⟩,unique⟩ := ih
      exact ⟨a,⟨ha,(same a ha).trans sel⟩,fun b hb =>
        unique b ⟨hb.1,(same b hb.1).symm.trans hb.2⟩⟩

theorem switch_ordered (ord : N.Ordered T) (link : N.edge = X.turn) :
    ∃ U c, Active X.L X.S X.G X.p U c ∧
      ∀ z, directions U c z = if z ∈ T then !(X.bits z) else X.bits z := by
  let U := fun v => toggle (X.A v) (realSlice T v)
  refine ⟨U,X.centerSwitch T,⟨X.now.funds,fun v =>
    (X.real_ordered ord link v).tight (X.exchange v) (X.now.peak v),
    X.center_ordered ord link⟩,?_⟩
  rintro (p | p)
  · simp [U,directions,toggle,bits]
  · rfl

theorem stable_switch {U c} (act : Active X.L X.S X.G X.p U c) :
    (X.refresh act).value = X.value ∧ (X.Witnessed → (X.refresh act).Witnessed) := by
  have total : eval U X.current = eval X.A X.current := Finset.sum_congr rfl fun v _ =>
    le_antisymm ((X.now.peak v).2 _ (act.peak v).1) ((act.peak v).2 _ (X.now.peak v).1)
  exact ⟨congrArg (fun y => y - ∑ r ∈ X.H, X.payment.fee r) total,id⟩

end TriangleFree.Search.Position

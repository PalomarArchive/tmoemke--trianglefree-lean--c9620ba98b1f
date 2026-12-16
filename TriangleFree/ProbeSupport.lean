-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeLaw

@[expose] public section

/-! A positive entry has a witnessing local transcript. On a transcript
of positive mass a procedure has at most one reported result, regardless
of how often it asks the same question. -/
namespace TriangleFree.Query.Probe

variable {V A X Y : Type} {k d e : ℕ}

def Reports : Probe V A X → X → Record V A → Prop
  | .done w, x, _ => w = x
  | .ask v next, x, z => ∃ a, (v,a) ∈ z ∧ (next a).Reports x z

variable {t : Probe V A X} {x : X} {z z' : Record V A}

theorem Reports.mono (h : t.Reports x z) (sub : z ⊆ z') : t.Reports x z' := by
  induction t with
  | done _ => exact h
  | ask _ _ ih =>
    obtain ⟨a, ha, hr⟩ := h
    exact ⟨a, sub ha, ih a hr⟩

variable [DecidableEq V] [DecidableEq A] [Fintype A] {L : Law V A k}

theorem Reports.unique (h : t.Reports x z) {w : X} (h' : t.Reports w z)
    (budget : z.card ≤ k) (pos : 0 < L.mass z) : x = w := by
  induction t with
  | done a => exact Eq.trans (Eq.symm h) h'
  | ask v _ ih =>
    obtain ⟨a, ha, hr⟩ := h
    obtain ⟨b, hb, hr'⟩ := h'
    have eq : a = b := by
      by_contra neq
      exact pos.ne' (L.conflict z budget v a b ha hb neq)
    subst b
    exact ih a hr hr'

variable [DecidableEq X] [DecidableEq Y] (t : Probe V A X) (u : Probe V A Y)
    (L : Law V A k) (s : Record V A)

theorem act_positive (ht : t.Within d) (p : Record V A → ℚ) (x : X)
    (hp : 0 < t.act (hit x) p s) :
    ∃ z, s ⊆ z ∧ z.card ≤ s.card + d ∧ 0 < p z ∧ t.Reports x z := by
  induction t generalizing d s with
  | done w =>
    have eq : w = x := by
      by_contra ne
      simp [act, hit, ne] at hp
    exact ⟨s, Finset.Subset.rfl, by omega, by simpa [act, hit, eq] using hp, eq⟩
  | ask v next ih =>
    cases d with
    | zero => exact False.elim ht
    | succ d =>
      rw [act] at hp
      have ex : ∃ a, 0 < (next a).act (hit x) p (insert (v,a) s) := by
        by_contra! h
        exact hp.not_ge (Finset.sum_nonpos fun a _ => h a)
      obtain ⟨a,pa⟩ := ex
      obtain ⟨z,sub,b,pos,r⟩ := ih a _ (ht a) pa
      have := Finset.card_insert_le (v,a) s
      exact ⟨z, Finset.Subset.trans (Finset.subset_insert _ _) sub, by omega, pos,
        a, sub (Finset.mem_insert_self _ _), r⟩

theorem positive (ht : t.Within d) (x : X) (hp : 0 < t.weight L s x) :
    ∃ z, s ⊆ z ∧ z.card ≤ s.card + d ∧ 0 < L.mass z ∧ t.Reports x z :=
  t.act_positive s ht L.mass x hp

theorem joint_positive (ht : t.Within d) (hu : u.Within e) (x : X) (y : Y)
    (hp : 0 < t.joint u L s x y) :
    ∃ z, s ⊆ z ∧ z.card ≤ s.card + d + e ∧ 0 < L.mass z ∧
      t.Reports x z ∧ u.Reports y z := by
  obtain ⟨r,sr,b,p,h⟩ := t.act_positive s ht _ x hp
  obtain ⟨z,rz,b',p',h'⟩ := u.act_positive r hu L.mass y p
  exact ⟨z,Finset.Subset.trans sr rz,by omega,p',h.mono rz,h'⟩

theorem joint_self (ht : t.Within d) (budget : s.card + d + d ≤ k)
    (x w : X) (ne : x ≠ w) : t.joint t L s x w = 0 := by
  rcases (t.joint_nonneg t L s ht ht budget x w).eq_or_lt with hz | hp
  · exact hz.symm
  obtain ⟨_,_,sz,pos,h,h'⟩ := t.joint_positive t L s ht ht x w hp
  exact False.elim (ne (h.unique h' (sz.trans budget) pos))

theorem test_self [Fintype X] (ht : t.Within d) (budget : s.card + d + d ≤ k)
    (f : X → ℚ) (x : X) :
    t.act (hit x) (t.act f L.mass) s = t.weight L s x * f x := by
  rw [joint_test, ← t.joint_sum_left t L s ht ht budget x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases eq : w = x
  · rw [eq]
  · rw [t.joint_self L s ht budget w x eq, zero_mul, zero_mul]

theorem act_eq_of_reports [Fintype X] [Fintype Y] (ht : t.Within d) (hu : u.Within e)
    (budget : s.card + d + e ≤ k) (f : X → ℚ) (g : Y → ℚ)
    (h : ∀ z, z.card ≤ k → 0 < L.mass z → ∀ x y, t.Reports x z → u.Reports y z → f x = g y) :
    t.act f L.mass s = u.act g L.mass s := by
  refine t.act_eq u L s ht hu budget f g ?_
  intro x y hp
  obtain ⟨z,_,sz,pos,hx,hy⟩ := t.joint_positive u L s ht hu x y hp
  exact h z (sz.trans budget) pos x y hx hy

end TriangleFree.Query.Probe

-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceGrow
public import StrongFace.FaceRestrict
public import StrongFace.FaceCoeff
import Mathlib.Data.Fintype.Pi

/-!
# Outer reduction

One pass discovers an exposed face containing all the real maximizers.
The next objective uses strictly fewer coordinates, even when the new
face happens to equal the old one.
-/
@[expose] public section
namespace StrongFace

variable {m : ℕ} {S : Set (Z m)} {O : Z m → Z m}
  {b : Z m} {J : Finset (Fin m)} {C : Mat m} {w : R m} {i : ℕ}

theorem Binary.finite (hs : Binary S) (hn : S.Nonempty) : S.Finite := by
  obtain ⟨x,hx⟩ := hn
  let f (z : Fin m → Fin 3) : Z m := fun j => x j + z j - 1
  apply (Set.finite_range f).subset
  intro y hy
  have bound (j) : -1 ≤ y j - x j ∧ y j - x j ≤ 1 := abs_le.mp (hs y hy x hx j)
  let z : Fin m → Fin 3 := fun j => ⟨(y j - x j + 1).toNat, by have := bound j; omega⟩
  refine ⟨z, ?_⟩
  funext j
  have := bound j
  simp only [f, z]
  omega

theorem opt_zero (F : Set (Z m)) : opt F 0 = F := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h,by simp [val]⟩⟩

theorem face_zero (F : Set (Z m)) : face F 0 = F := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h,by simp⟩⟩

theorem coeff_one (u : R m) : coeff u 1 = u := by
  funext i
  simp [coeff, val, Matrix.one_apply, mul_ite, apply_ite (fun x : ℤ => (x : ℝ))]

def queryCap (m k : ℕ) := (1 + 2*m*(m+1))*k

def loop : ℕ → Finset (Fin m) → Z m → Mat m → Plan m
  | 0, _, b, _ => .done b
  | k+1, J, b, C =>
    .measure C fun result =>
      match result with
      | none => .done b
      | some p =>
        .ask (pack (budget m) b p) fun x =>
          grow J b (freeze p) (freeze x) (fun I M c =>
            loop k I (freeze (pack (budget m) b (fastCut c M I p)))
              (freezeMat (fastTransform c M I C))) (m+1) ∅ 1 (Cofactors.initial m)

def plan (m : ℕ) : Plan m := loop m Finset.univ 0 1

theorem loop_spec {k q : ℕ} (hs : Binary S) (ho : Correct S O)
    (hi : i + k ≤ m) (hj : J.card ≤ k)
    (hb : Bdd b (reserve m i)) (hc : ∀ a l, |C a l| ≤ reserve m i)
    (hw : supp J (coeff w C)) (hq : queryCap m k ≤ q) :
    Valid O w (fun z => face S z = opt (face S b) (coeff w C)) (loop k J b C) q k := by
  induction k generalizing i J b C q with
  | zero =>
    have hz : coeff w C = 0 := by
      have hh := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hj)
      exact funext fun j => hw j (by simp [hh])
    rw [loop, hz, opt_zero]
    exact ⟨by rw [Plan.Safe]; exact fun a => (hb a).trans (reserve_mono (by omega)),
      by rw [Plan.run]⟩
  | succ k ih =>
    have hstep : i+1 ≤ m := by omega
    rw [loop]
    refine Valid.measure (fun a l => (hc a l).trans (reserve_mono (by omega))) (by omega) ?_
    rw [ideal]
    by_cases hz : coeff w C = 0
    · rw [ite_eq_left hz, hz, opt_zero]
      exact ⟨by rw [Plan.Safe]; exact fun a => (hb a).trans (reserve_mono (by omega)),
        by rw [Plan.run]⟩
    rw [ite_eq_right hz]
    obtain ⟨hsupp,hsize,hit,hr⟩ := round_spec hw hz (scale_pos m)
    let p := roundPrice (coeff w C) (scale m)
    have hl : Bdd p (budget m) := fun j => (hsize j).trans (scale_budget m)
    have hq' : queryCap m k + 2*m*(m+1) + 1 ≤ q := by
      unfold queryCap at *
      rw [Nat.mul_succ] at hq
      omega
    refine Valid.ask (fun a => (packed_cost hb hl a).trans (reserve_mono hstep)) (by omega) ?_
    let x := O (pack (budget m) b p)
    have hx : x ∈ face (face S b) p := packed_best hs ho b hl
    have eq : q-1 = (q-1-2*m*(m+1)) + 2*m*(m+1) := by omega
    rw [eq, Nat.add_sub_cancel]
    simp only [freeze_eq,freezeMat_eq,Cofactors.initial_spec]
    refine grow_spec hs ho hb hstep hsize hx ?_ (Frame.start J p) (by simp)
    intro I M fr hclean r hrem
    have hsmall : Bdd (cut M I p) (budget m) := fun l =>
      (cut_bound fr.small (tol_pos _ _).le fr.near hsize (scale_pos _).le l).trans
        (cut_budget fr.count)
    have hc' (a l) : |transform M I C a l| ≤ reserve m (i+1) :=
      (transform_bound I fr.small (reserve_pos _ _).le hc a l).trans reserve_transform
    have eqC : coeff w (transform M I C) = reprice M I (coeff w C) := transform_val _ _ _ _
    have hs' : supp I (coeff w (transform M I C)) := by
      rw [eqC]
      exact reprice_supp fr.unit
    have hm := opt_nonempty ((hs.face b).finite ⟨_,ho b⟩) ⟨_,ho b⟩ (coeff w C)
    have step := restrict_opt (hs.face b) hx hm fr.small fr.nonsing fr.unit
      (tol_pos _ _).le fr.near (probe_gt _ _) (probe_large _ _) hsupp hw hr hclean
    have lt := fr.shrink hsupp hit
    have recStep := ih (q := r) (by omega) (by omega) (packed_cost hb hsmall) hc' hs' (by omega)
    rw [eqC, pack_face hs ⟨_,ho b⟩ (budget_pos _).le hsmall, step] at recStep
    exact recStep

theorem plan_spec (hs : Binary S) (ho : Correct S O) (w : R m) :
    Valid O w (fun z => face S z = opt S w) (plan m) (queryCap m m) m := by
  have hb : Bdd (0 : Z m) (reserve m 0) := by simp [Bdd, reserve]
  have hc : ∀ a l, |(1 : Mat m) a l| ≤ reserve m 0 := by
    intro a l
    rw [Matrix.one_apply]
    split <;> simp [reserve]
  have hw : supp Finset.univ (coeff w 1) := by simp [supp]
  have vok := loop_spec (k := m) hs ho (by omega) (by simp) hb hc hw le_rfl
  rw [coeff_one, face_zero] at vok
  exact vok

end StrongFace

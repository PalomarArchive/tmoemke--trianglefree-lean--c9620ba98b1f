-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceBudget
public import StrongFace.FaceRound
public import StrongFace.FacePack

/-!
A batch charges both signs at each coordinate. A measurement requests
normalized prices for a linear transformation of the original weights.
-/
@[expose] public section
namespace StrongFace

variable {m : ℕ}

inductive Plan (m : ℕ) where
  | done (b : Z m)
  | ask (r : Z m) (k : Z m → Plan m)
  | batch (rs : Fin m → Bool → Z m) (k : (Fin m → Bool → Z m) → Plan m)
  | measure (C : Mat m) (k : Option (Z m) → Plan m)

abbrev ReaderFn (m : ℕ) := Mat m → Option (Z m)
noncomputable def coeff (w : R m) (C : Mat m) : R m := fun i => val w (C i)
noncomputable def ideal (w : R m) (C : Mat m) : Option (Z m) :=
  if coeff w C = 0 then none else some (roundPrice (coeff w C) (scale m))

def Plan.run (O : Z m → Z m) (read : ReaderFn m) : Plan m → Z m
  | .done b => b
  | .ask r k => (k (O r)).run O read
  | .batch rs k => (k (fun j s => O (rs j s))).run O read
  | .measure C k => (k (read C)).run O read

/-- Two counters for the actual path and a common magnitude bound
for every price, every matrix entry and the returned objective. -/
def Plan.Safe (O : Z m → Z m) (read : ReaderFn m) (B : ℤ) :
    Plan m → ℕ → ℕ → Prop
  | .done b, _, _ => Bdd b B
  | .ask r k, q, t => Bdd r B ∧ 1 ≤ q ∧ (k (O r)).Safe O read B (q-1) t
  | .batch rs k, q, t =>
    (∀ j s, Bdd (rs j s) B) ∧ 2*m ≤ q ∧
      (k (fun j s => O (rs j s))).Safe O read B (q-2*m) t
  | .measure C k, q, t =>
    (∀ i j, |C i j| ≤ B) ∧ 1 ≤ t ∧ (k (read C)).Safe O read B q (t-1)

def Valid (O : Z m → Z m) (w : R m) (P : Z m → Prop)
    (prog : Plan m) (q t : ℕ) : Prop :=
  prog.Safe O (ideal w) (reserve m m) q t ∧ P (prog.run O (ideal w))

theorem Plan.Safe.output {O : Z m → Z m} {read : ReaderFn m} {B : ℤ}
    {p : Plan m} {q t : ℕ} (h : p.Safe O read B q t) : Bdd (p.run O read) B := by
  induction p generalizing q t with
  | done => rw [Plan.run]; rwa [Plan.Safe] at h
  | ask _ _ ih => rw [Plan.Safe] at h; rw [Plan.run]; exact ih _ h.2.2
  | batch _ _ ih => rw [Plan.Safe] at h; rw [Plan.run]; exact ih _ h.2.2
  | measure _ _ ih => rw [Plan.Safe] at h; rw [Plan.run]; exact ih _ h.2.2

variable {O : Z m → Z m} {w : R m} {P : Z m → Prop} {q t : ℕ}

theorem Valid.batch {rs : Fin m → Bool → Z m} {k : (Fin m → Bool → Z m) → Plan m}
    (hb : ∀ j s, Bdd (rs j s) (reserve m m)) (hq : 2*m ≤ q)
    (h : Valid O w P (k (fun j s => O (rs j s))) (q-2*m) t) :
    Valid O w P (.batch rs k) q t := by
  exact ⟨by rw [Plan.Safe]; exact ⟨hb,hq,h.1⟩, by rw [Plan.run]; exact h.2⟩

theorem Valid.ask {r : Z m} {k : Z m → Plan m}
    (hb : Bdd r (reserve m m)) (hq : 1 ≤ q)
    (h : Valid O w P (k (O r)) (q-1) t) :
    Valid O w P (.ask r k) q t := by
  exact ⟨by rw [Plan.Safe]; exact ⟨hb,hq,h.1⟩, by rw [Plan.run]; exact h.2⟩

theorem Valid.measure {C : Mat m} {k : Option (Z m) → Plan m}
    (hb : ∀ i j, |C i j| ≤ reserve m m) (ht : 1 ≤ t)
    (h : Valid O w P (k (ideal w C)) q (t-1)) :
    Valid O w P (.measure C k) q t := by
  exact ⟨by rw [Plan.Safe]; exact ⟨hb,ht,h.1⟩, by rw [Plan.run]; exact h.2⟩

end StrongFace

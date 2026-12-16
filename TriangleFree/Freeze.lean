-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SplitPrices
public import TriangleFree.Frame
public import TriangleFree.Seed
public import TriangleFree.InstallBits

@[expose] public section

/-!
Freeze adjustments on hidden wires and charges of absorbed centers.
The remaining prices are supported entirely on unchanged coordinates,
so adding them commutes with the fiber maximum. This gives regularity
of the stored table even after removing those remaining prices.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k : ℕ}

theorem Changes.of_congr {S : Domain n m} {G H : Table n m ℝ}
    (eq : ∀ v, ∀ X ∈ S v, G v X = H v X) {x : Port n m → ℤ} {a : ℝ}
    (var : Changes S G x a) : Changes S H x a := by
  have same (X) (hx : accepts S X) : eval X G = eval X H :=
    Finset.sum_congr rfl fun v _ => eq v _ (hx v)
  induction var with
  | zero => exact .zero
  | pair X Y hx hy =>
    rw [same X hx,same Y hy]
    exact .pair X Y hx hy
  | add _ _ u v => exact u.add v
  | scale c _ u => exact u.scale c

theorem Layout.Regular.congr {M : Layout (Port n m)} {S : Domain n m} {G H : Table n m ℝ}
    (h : M.Regular S G) (eq : ∀ v, ∀ X ∈ S v, G v X = H v X) : M.Regular S H :=
  fun x var => h x (var.of_congr fun v X hx => (eq v X hx).symm)

namespace Layout.Round

theorem freeze {P : Type*} [Fintype P] {M : Layout P} (T : M.Round k)
    (pos : 0 < k) {p : P → ℝ} (hp : M.Legal p) (nonneg : ∀ a, M.marked a → 0 ≤ p a) :
    ∃ q, M.Legal (p-q) ∧ (T.next pos).Legal q ∧ (∀ a, ¬T.away a → q a = 0) ∧
      (∀ a ∈ T.fresh, q a = 0) ∧ (∀ a, T.away a → a ∉ T.fresh → q a = p a) ∧
      (∀ a, M.marked a → 0 ≤ (p-q) a) ∧ (∀ a, (T.next pos).marked a → 0 ≤ q a) := by
  classical
  obtain ⟨q,frozen,legal,hide,fresh,keep⟩ := T.split pos hp
  refine ⟨q,frozen,legal,hide,fresh,keep,?_,?_⟩
  · intro a ha
    rw [Pi.sub_apply]
    by_cases h : T.away a
    · by_cases hf : a ∈ T.fresh
      · rw [fresh a hf,sub_zero]
        exact nonneg a ha
      rw [keep a h hf,sub_self]
    rw [hide a h,sub_zero]
    exact nonneg a ha
  rintro a ⟨g,hg,ha⟩
  rcases (T.mem_next pos).mp hg with rfl | old
  · rw [fresh a ha]
  have no : a ∉ T.fresh := fun h => Finset.disjoint_left.mp (T.fresh_apart old) h ha
  rw [keep a (T.untouched_away old ha) no]
  exact nonneg a ⟨g,(T.mem_untouched.mp old).1,ha⟩

variable {L : Layout (Port n m)} (T : L.Round k) (A : Assignment n m)
    (S : Domain n m) (G : Table n m ℝ) (p q : Port n m → ℝ)
    (hide : ∀ a, ¬T.away a → q a = 0)

include hide

theorem price_outside (v : Fin n) (X : Word m) :
    priceScore q v (T.proj A v X) = priceScore q v X := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : T.away (v,j)
  · have eq : T.proj A v X j = X j := T.project_outside A (fun _ => X) (v,j) h
    rw [eq]
  rw [hide (v,j) h,zero_mul,zero_mul]

theorem freeze_score (v : Fin n) :
    FiberMax (S v) (shift G p v) (T.proj A v) (shift (T.score A S (shift G (p-q))) q v) := by
  have eq (X) : shift G p v X =
      shift G (p-q) v X + priceScore q v (T.proj A v X) := by
    rw [T.price_outside A q hide]
    change shift G p v X = shift (shift G (p-q)) q v X
    rw [shift_add,sub_add_cancel]
  have f := T.fiber A S (shift G (p-q)) v
  constructor
  · intro X hx
    rw [eq,shift]
    exact add_le_add_left (f.bound X hx) _
  intro U hu
  obtain ⟨X,hx,rfl,hX⟩ := f.attained U hu
  exact ⟨X,hx,rfl,by rw [eq,hX]; rfl⟩

theorem freeze_regular (pos : 0 < k) (legal : (T.next pos).Legal q)
    (reg : (T.next pos).Regular (T.dom A S) (T.score A S (shift G p))) :
    (T.next pos).Regular (T.dom A S) (T.score A S (shift G (p-q))) := by
  have live : (T.next pos).Regular (T.dom A S) (shift (T.score A S (shift G (p-q))) q) := by
    refine reg.congr fun v => ?_
    exact (T.fiber A S (shift G p) v).unique (T.freeze_score A S G p q hide v) (fun _ _ => rfl)
  have stored := Layout.regular_shift live ((T.next pos).legal_neg legal)
  rwa [shift_add,add_neg_cancel,shift_zero] at stored

end Layout.Round
end TriangleFree.Search

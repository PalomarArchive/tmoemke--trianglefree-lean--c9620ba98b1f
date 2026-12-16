-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeSupport
public import TriangleFree.DualSigned

@[expose] public section

/-!
Converting adaptive star queries to the signed tests in the comparison.
Each port has a designated reader. Other observations seeing it need only
agree on positive transcripts. Large gates can be balanced by adding
conditional identities one path at a time.
-/
namespace TriangleFree.Query.Probe
open TriangleFree.Dual

variable {V A X : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
  [DecidableEq X] [Fintype X] {k d n m : ℕ}

theorem payoff_sum {ι : Type} [Fintype ι] (t : Probe V A X)
    (f : ι → X → ℚ) (L : Law V A k) (s : Record V A) :
    ∑ i, t.act (f i) L.mass s = t.act (fun x => ∑ i, f i x) L.mass s := by
  simp only [act_split (t := t) (p := L.mass) (s := s) (f := fun x => ∑ i, f i x),
    Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i => t.act (hit x) L.mass s * f i x)]
  exact Finset.sum_congr rfl fun i _ => t.act_split (f i) L.mass s

theorem payoff_neg (t : Probe V A X) (f : X → ℚ) (L : Law V A k) (s : Record V A) :
    t.act (fun x => -f x) L.mass s = -t.act f L.mass s := by
  rw [act_split, t.act_split f]
  simp only [mul_neg, Finset.sum_neg_distrib]

theorem payoff_zero (t : Probe V A X) (ht : t.Within d) (f : X → ℚ)
    (L : Law V A k) (s : Record V A) (budget : s.card + d ≤ k)
    (h : ∀ z, z.card ≤ k → 0 < L.mass z → ∀ x, t.Reports x z → f x = 0) :
    t.act f L.mass s = 0 := by
  rw [act_split]
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases (t.weight_nonneg L s ht budget x).eq_or_lt with hz | hp
  · exact mul_eq_zero_of_left hz.symm _
  obtain ⟨z,_,sz,pos,r⟩ := t.positive L s ht x hp
  rw [h z (sz.trans budget) pos x r, mul_zero]

section

variable {C : Type} (W : Wires n m) (L : Law V A k) (tree : C → Probe V A X)
    (bd : ∀ c, (tree c).Within d) (budget : 3*d ≤ k)
    (see : C → Finset (Port n m)) (signal : C → X → Port n m → ℚ)
    (reader : Port n m → C)
    (agree : ∀ z, z.card ≤ k → 0 < L.mass z → ∀ p c, p ∈ see c →
      ∀ x y, (tree (reader p)).Reports x z → (tree c).Reports y z →
        signal (reader p) x p = signal c y p)
    (paired : ∀ z, z.card ≤ k → 0 < L.mass z → ∀ p x y,
      (tree (reader p)).Reports x z → (tree (reader (W.rev p))).Reports y z →
        signal (reader (W.rev p)) y (W.rev p) = -signal (reader p) x p)
    (balance : ∀ v (s : Record V A), s.card ≤ d → ∑ i,
      (tree (reader (v,i))).act (fun x => signal (reader (v,i)) x (v,i)) L.mass s = 0)

def observations : Observations W C X where
  visible := see
  signal := signal
  mass c := (tree c).weight L ∅
  joint c b := (tree c).joint (tree b) L ∅
  moment p c x := (tree c).act (hit x)
    ((tree (reader p)).act (fun y => signal (reader p) y p) L.mass) ∅
  nonneg c := (tree c).weight_nonneg L ∅ (bd c) (by simp; omega)
  unit c := ((tree c).weight_sum L ∅ (bd c) (by simp; omega)).trans L.unit
  joint_nonneg c b := (tree c).joint_nonneg (tree b) L ∅ (bd c) (bd b) (by simp; omega)
  marginal c b := (tree c).joint_sum (tree b) L ∅ (bd c) (bd b) (by simp; omega)
  consistent := by
    intro c b y p seen
    rw [← joint_test]
    apply (tree b).act_congr _ ∅ (bd b)
    intro z _ sz
    exact (tree (reader p)).act_eq_of_reports (tree c) L z (bd _) (bd _)
      (by simp at sz; omega) _ _ fun r hr pos => agree r hr pos p c seen
  self := by
    intro c x p seen
    rw [← (tree c).test_self L ∅ (bd c) (by simp; omega)
      (fun y => signal c y p) x]
    apply (tree c).act_congr _ ∅ (bd c)
    intro z _ sz
    exact (tree (reader p)).act_eq_of_reports (tree c) L z (bd _) (bd _)
      (by simp at sz; omega) _ _ fun r hr pos => agree r hr pos p c seen
  paired := by
    intro p c y
    rw [← act_neg]
    apply (tree c).act_congr _ ∅ (bd c)
    intro z _ sz
    rw [← payoff_neg]
    exact (tree (reader (W.rev p))).act_eq_of_reports (tree (reader p)) L z (bd _) (bd _)
      (by simp at sz; omega) _ _ fun r hr pos x y' hx hy => paired r hr pos p y' x hy hx
  balanced := by
    intro v c y
    rw [← act_sum, ← (tree c).act_zero (hit y) ∅]
    apply (tree c).act_congr _ ∅ (bd c)
    intro z _ sz
    exact balance v z (by simpa using sz)

end

/-- If each gate has one local procedure seeing all its terminals, pointwise
balance on positive transcripts suffices. -/
def gateObservations (W : Wires n m) (L : Law V A k) (tree : Fin n → Probe V A X)
    (bd : ∀ v, (tree v).Within d) (budget : 3*d ≤ k)
    (signal : Fin n → X → Fin m → ℚ)
    (paired : ∀ z, z.card ≤ k → 0 < L.mass z → ∀ p : Port n m, ∀ x y,
      (tree p.1).Reports x z → (tree (W.rev p).1).Reports y z →
        signal (W.rev p).1 y (W.rev p).2 = -signal p.1 x p.2)
    (balance : ∀ z, z.card ≤ k → 0 < L.mass z → ∀ v x, (tree v).Reports x z →
      ∑ i, signal v x i = 0) : Observations W (Fin n) X := by
  refine observations W L tree bd budget (fun v => Finset.univ.filter fun p => p.1 = v)
    (fun v x p => signal v x p.2) Prod.fst ?_ paired ?_
  · intro z hz pos p c seen x y hx hy
    have eq := (Finset.mem_filter.mp seen).2
    subst c
    rw [hx.unique hy hz pos]
  · intro v s hs
    change ∑ i, (tree v).act (fun x => signal v x i) L.mass s = 0
    rw [payoff_sum (tree v) (fun i x => signal v x i)]
    exact (tree v).payoff_zero (bd v) _ L s (by omega)
      (fun z hz pos => balance z hz pos v)

end TriangleFree.Query.Probe

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignSlots

@[expose] public section

/-!
The slot interface preserves the sum of the signs and the load change
of each group. Flipping any union of turns preserves degree two.
-/
namespace TriangleFree.Graph
open Signs Finset
variable {n m : ℕ} {G : Graph n m} {M N : DoubleWord n m}
    {x : DSite n} {f : TurnMap n m} {z : Signals n m}
    {R : DSite n → DLink n m → DLink n m → Prop} (ht : G.Turns M N z f R)
include ht

theorem Turns.cancel (W : Finset (Fin (m+2))) (a : Fin (m+2) → ℤ)
    (active : ∀ i ∈ W, G.ChangeAt M N x i)
    (closed : ∀ i ∈ W, f x i ∈ W)
    (opp : ∀ i, G.ChangeAt M N x i → a (f x i) = -a i) :
    ∑ i ∈ W, a i = 0 := by
  refine sum_involution (fun i _ => f x i) ?_ ?_ closed ?_
  · intro i hi
    rw [opp _ (active i hi),add_neg_cancel]
  · exact fun i hi _ => (ht.turn x i (active i hi)).2.2.1
  · exact fun i hi => (ht.turn x i (active i hi)).2.1

theorem Turns.cross_sum (g : Finset (Fin (m+2))) (a : Fin (m+2) → ℤ)
    (off : ∀ i, ¬ G.ChangeAt M N x i → a i = 0)
    (opp : ∀ i, G.ChangeAt M N x i → a (f x i) = -a i) :
    ∑ i ∈ G.crossing M N x f g, a i = ∑ i ∈ g, a i := by
  have eq : ∑ i ∈ G.changes M N x ∩ g, a i = ∑ i ∈ g, a i := by
    refine sum_subset inter_subset_right ?_
    intro i hi h
    exact off i (fun ha => h (mem_inter.mpr ⟨(G.mem_changes _ _ _ _).mpr ha,hi⟩))
  let W := (G.changes M N x ∩ g).filter fun i => f x i ∈ g
  have active (i : Fin (m+2)) (hi : i ∈ W) : G.ChangeAt M N x i :=
    (G.mem_changes _ _ _ _).mp (mem_inter.mp (mem_filter.mp hi).1).1
  have closed (i : Fin (m+2)) (hi : i ∈ W) : f x i ∈ W := by
    obtain ⟨a',inv,_⟩ := ht.turn x i (active i hi)
    obtain ⟨h,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(G.mem_changes _ _ _ _).mpr a',hf⟩,
      by rw [inv]; exact (mem_inter.mp h).2⟩
  have zero := ht.cancel W a active closed opp
  rw [← eq,← zero_add (∑ i ∈ G.crossing M N x f g, a i),← zero]
  exact sum_filter_add_sum_filter_not _ _ _

theorem Turns.cross_sign (hz : G.incSign M N z) (x : DSite n) (g : Finset (Fin (m+2))) :
    ∑ i ∈ G.crossing M N x f g, z x.1 x.2 i = ∑ i ∈ g, z x.1 x.2 i := by
  exact ht.cross_sum g _ (fun i hn => hz.off _ _ i (not_ne_iff.mp hn))
    (fun i hi => (ht.turn x i hi).2.2.2.2)

omit ht in
theorem sum_tint (G : Graph n m) (M N : DoubleWord n m) (x : DSite n) (g : Finset (Fin (m+2))) :
    ∑ i ∈ g, G.tint M N x i =
      ((∑ i ∈ g, (G.slots N x.1 x.2 i).toNat : ℕ) : ℤ) -
      ((∑ i ∈ g, (G.slots M x.1 x.2 i).toNat : ℕ) : ℤ) := by
  simp only [tint, sum_sub_distrib, Nat.cast_sum]

theorem Turns.cross_load (x : DSite n) (g : Finset (Fin (m+2))) :
    ∑ i ∈ G.crossing M N x f g, G.tint M N x i =
      ((∑ i ∈ g, (G.slots N x.1 x.2 i).toNat : ℕ) : ℤ) -
      ((∑ i ∈ g, (G.slots M x.1 x.2 i).toNat : ℕ) : ℤ) := by
  rw [← G.sum_tint]
  exact ht.cross_sum g _
    (fun _ hn => by unfold ChangeAt at hn; rw [tint,not_ne_iff.mp hn,sub_self])
    (fun i hi => (ht.turn x i hi).2.2.2.1)

theorem Turns.flip_degree (hM : G.DoubleFeasible M) (W : Finset (Fin (m+2)))
    (active : ∀ i ∈ W, G.ChangeAt M N x i)
    (closed : ∀ i ∈ W, f x i ∈ W) :
    ∑ i, (if i ∈ W then G.slots N x.1 x.2 i else G.slots M x.1 x.2 i).toNat = 2 := by
  have zero := ht.cancel W (G.tint M N x) active closed (fun i hi => (ht.turn x i hi).2.2.2.1)
  have eq : (∑ i, (((if i ∈ W then G.slots N x.1 x.2 i else G.slots M x.1 x.2 i).toNat : ℕ) : ℤ)) -
      ∑ i, ((G.slots M x.1 x.2 i).toNat : ℤ) = ∑ i ∈ W, G.tint M N x i := by
    rw [← sum_sub_distrib]
    conv => rhs; rw [← univ_inter W,← filter_mem_eq_inter,sum_filter]
    unfold tint
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [zero,← Nat.cast_sum,← Nat.cast_sum,G.slots_count hM] at eq
  exact_mod_cast sub_eq_zero.mp eq

end TriangleFree.Graph

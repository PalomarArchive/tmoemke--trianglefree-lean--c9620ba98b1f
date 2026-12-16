-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbePair
public import TriangleFree.StarExchange

@[expose] public section

/-! Any nonzero balanced change at a two-slot gate splits into two parts,
each crossing every test at most once in net. Both parts give allowed
changes from the same reference word. -/
namespace TriangleFree.Dual.SignedBits
variable {m : ℕ} {b : Vec m} {X Y : Word m} {ok : Fin m → Prop}

theorem Match.split (h : Match X Y b) (hx : TwoBits ok X) (hy : TwoBits ok Y)
    (total : ∑ i, b i = 0) (nz : ∃ i, b i ≠ 0) :
    ∃ (R S : Word m) (p q : Vec m), TwoBits ok R ∧ TwoBits ok S ∧
      (∀ w, value w X + value w Y = value w R + value w S) ∧
      Match X R p ∧ Match X S q ∧ UnitCuts p ∧ UnitCuts q ∧ ∀ k, b k = p k + q k := by
  obtain ⟨i,hi⟩ := nz
  have degree : ∑ i, diff X Y i = 0 := by
    simp only [diff, Finset.sum_sub_distrib, hx.2, hy.2, sub_self]
  obtain ⟨j,ne,opp,op⟩ := h.partner total degree hi
  have di : X i ≠ Y i := by
    intro eq
    exact hi (abs_eq_zero.mp ((h i).trans (by rw [(diff_zero_iff X Y i).mpr eq,abs_zero])))
  have dj : X j ≠ Y j := by
    intro eq
    apply di
    apply (diff_zero_iff X Y i).mp
    have hj := (diff_zero_iff X Y j).mpr eq
    linarith
  have rev : diff Y X j = -diff Y X i := by unfold diff at *; linarith
  have one : |b i| = 1 := by
    rcases h.cases i with z | z | z
    · exact (hi z).elim
    · simp [z]
    · simp [z]
  have zero : ∑ k, takeTwo b i j k = 0 := by rw [sum_takeTwo _ ne,opp,add_neg_cancel]
  have two : ∑ k, |takeTwo b i j k| = 2 := by
    rw [variation_takeTwo _ ne,opp,abs_neg,one]
    norm_num
  refine ⟨flip X i j, flip Y i j, takeTwo b i j, fun k => b k - takeTwo b i j k,
    pair_bits hx hy di dj ne op, pair_bits hy hx di.symm dj.symm ne rev,
    fun w => flip_preserves_value w di dj, ?_, ?_, unitCuts_of_variation zero two.le,
    unitCuts_of_variation ?_ ?_, fun _ => by ring⟩
  · intro k
    rw [(change_pair di dj k).1]
    unfold takeTwo
    split
    · exact h k
    · rfl
  · intro k
    rw [(change_pair di dj k).2]
    by_cases ch : k = i ∨ k = j
    · simp [takeTwo,ch]
    · simpa [takeTwo,ch] using h k
  · rw [Finset.sum_sub_distrib,total,zero,sub_zero]
  · rw [variation_sub,two]
    linarith [h.total hx hy]

theorem Match.group (h : Match X Y b) (hx : TwoBits ok X) (hy : TwoBits ok Y)
    (total : ∑ i, b i = 0) {L : Finset (Finset (Fin m))} (lam : Compatible L) :
    ∃ (R S : Word m), TwoBits ok R ∧ TwoBits ok S ∧
      (∀ w, value w X + value w Y = value w R + value w S) ∧
      ∀ T ∈ L, marked T X R + marked T X S = |∑ i ∈ T, b i| := by
  by_cases small : ∀ T ∈ L, |∑ i ∈ T, b i| ≤ 1
  · refine ⟨X,Y,hx,hy,fun _ => rfl,fun T ht => ?_⟩
    rw [h.small T (small T ht)]
    simp [marked]
  push Not at small
  obtain ⟨U,hu,gt⟩ := small
  have nz : ∃ i, b i ≠ 0 := by
    by_contra! no
    norm_num [no] at gt
  obtain ⟨R,S,p,q,hr,hs,eq,pr,qs,hp,hq,add⟩ := h.split hx hy total nz
  have tight := h.large U gt
  simp only [add, Finset.sum_add_distrib] at tight
  refine ⟨R,S,hr,hs,eq,fun T ht => ?_⟩
  rw [pr.small T (hp _), qs.small T (hq _), tight_laminar hp hq tight (lam T ht U hu)]
  simp only [add, Finset.sum_add_distrib]

end TriangleFree.Dual.SignedBits

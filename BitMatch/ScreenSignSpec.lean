-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenSign
public import BitMatch.ScreenBaseSpec
public import TriangleFree.FilterSign

@[expose] public section

/-! Indexed retrieval of entry labels agrees with the support order used
in the graph proof, including slack positions and unused labels. -/
namespace BitMatch.Scan
open TriangleFree Graph Finset
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))
  (p : Fin n × Star m) (b : Bool) (i : Fin (m+2))

theorem oldBit_spec :
    oldBit (raw G M s,rep p,b,i.val) = G.slots (G.double M) b p.1 i := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · rw [slots_ordinary]
    apply Bool.eq_iff_iff.mpr
    simp only [oldBit, raw_m, Fin.val_castAdd, j.isLt, decide_true, ite_true, raw_word,
      rep, Bool.and_eq_true, endsAt_spec, decide_eq_true_eq, mem_starEdges,
      DoubleWord.side, first_double, second_double, ite_self]
  · have du : (raw G M s).2.2.1 = List.ofFn M := rfl
    rw [slots_slack]
    simp only [oldBit, raw_m, Fin.val_natAdd, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      decide_false, Bool.false_eq_true, ite_false, decide_eq_true_eq, Nat.add_eq_left,
      rep, du, deg_spec, double, DoubleWord.slack₀_pack, DoubleWord.slack₁_pack,
      ← card_starEdges]
    split <;> split <;> first | omega | (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; norm_cast)

theorem newBit_spec :
    newBit (raw G M s,rep p,b,i.val) = starSlots p.2 b i := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · rw [starSlots_ordinary]
    cases b <;> simp [newBit, side, rep, starCode, j.isLt, mem_smallCode]
  · rw [starSlots_slack]
    simp only [newBit, raw_m, Fin.val_natAdd, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      decide_false, Bool.false_eq_true, ite_false, decide_eq_true_eq, Nat.add_eq_left, rep, starCode]
    split <;> split <;> first | rfl | omega

def supportAt : Finset (Place m) :=
  present (fun c => G.slots (G.double M) c p.1) ∪ present (starSlots p.2)

theorem occupied_spec :
    occupied (raw G M s,rep p,b,i.val) = true ↔ (b,i) ∈ supportAt G M p := by
  simp only [occupied, oldBit_spec, newBit_spec, Bool.or_eq_true, supportAt, mem_union, mem_present]

theorem key_spec : key (raw G M s,b,i.val) = indexKey (b,i) := by
  cases b <;> simp [key,indexKey]

theorem labelRank_spec :
    labelRank (raw G M s,rep p,b,i.val) = rankBefore (supportAt G M p) (b,i) := by
  simp only [labelRank, earlier, raw_m, card_range, Bool.and_eq_true, occupied_spec,
    decide_eq_true_eq, key_spec]
  have e : (supportAt G M p).filter (fun q => indexKey q < indexKey (b,i)) =
      univ.filter (fun q => q ∈ supportAt G M p ∧ indexKey q < indexKey (b,i)) := by
    ext; simp
  rw [rankBefore, e, card_filter, card_filter, card_filter, Fintype.sum_prod_type,
    Fintype.sum_bool]

@[simp] theorem sign_spec :
    sign (raw G M s,rep p,b,i.val) = G.readSign (G.double M) p.1 p.2 b i := by
  simp only [sign, labelRank_spec, occupied_spec, readSign, getLabel]
  unfold supportAt
  split
  · simp only [rep, starCode, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split <;> simp
  · rfl

@[simp] theorem sign_ordinary (j : Fin m) :
    sign (raw G M s,rep p,b,j.val) =
      G.readSign (G.double M) p.1 p.2 b (Fin.castAdd 2 j) :=
  sign_spec G M s p b (Fin.castAdd 2 j)

@[simp] theorem sign_slack (t : Fin 2) :
    sign (raw G M s,rep p,b,m+t.val) =
      G.readSign (G.double M) p.1 p.2 b (Fin.natAdd m t) :=
  sign_spec G M s p b (Fin.natAdd m t)

theorem both_flags (f : Bool → Bool) : [false,true].all f = true ↔ ∀ b, f b = true := by
  simp [Bool.forall_bool]

theorem signed_spec : signed (raw G M s) = G.checkSign (G.double M) s := by
  apply Bool.eq_iff_iff.mpr
  simp only [signed, checkSign, Bool.and_eq_true, scanAll_iff, raw_s, all_cells, signLocal,
    signPairs, both_flags, raw_m, all_range, imp_test, no_test, decide_eq_true_eq,
    oldBit_spec, newBit_spec, unitSign, sum_range, sign_spec, sign_slack,
    sign_ordinary, raw_edges]
  simp only [Bool.or_eq_true, decide_eq_true_eq, rep, Fin.val_inj, ne_eq]

end BitMatch.Scan

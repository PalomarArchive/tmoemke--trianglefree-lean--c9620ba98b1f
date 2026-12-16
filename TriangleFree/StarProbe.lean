-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarLift
public import TriangleFree.StarObjective
public import TriangleFree.ProbeObservations
public import TriangleFree.SignIndex

@[expose] public section

/-! One star observation per gate. Both copies are read together. -/
namespace TriangleFree.Graph.Ordinary
open TriangleFree.Dual Query DoubleWord Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m)

noncomputable def ask (p : Fin (gates n)) : Probe (Fin n) (Star m) (Star m) :=
  .ask ((site n).symm p).2 Probe.done

theorem depth (p : Fin (gates n)) : (ask (m := m) p).Within 1 := fun _ => trivial

theorem answer {p : Fin (gates n)} {a : Star m} {s : Finset (Fin n × Star m)}
    (h : (ask p).Reports a s) : (((site n).symm p).2,a) ∈ s := by
  obtain ⟨x,hx,he⟩ := h
  change x = a at he
  exact he ▸ hx

theorem observed (P : Law (Fin n) (Star m) k) (p : Fin (gates n)) (a : Star m) :
    (ask p).weight P ∅ a = P.mass {(((site n).symm p).2,a)} := by
  simp [ask, Probe.weight, Probe.act, Probe.hit]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp
  · intro b _ hn; simp [hn]

noncomputable def word (p : Fin (gates n)) (a : Star m) :=
  starSlots a ((site n).symm p).1

theorem word_valid (p : Fin (gates n)) (a : Star m) {s : Finset (Fin n × Star m)}
    (ok : G.starOK s) (ha : (((site n).symm p).2,a) ∈ s) :
    word p a ∈ domain G p := by
  let x := (site n).symm p
  let side := fun t : Star m => if x.1 then t.2.1 else t.1
  have good : G.StarSide s side := by
    unfold side
    cases x.1
    · exact ok.1
    · exact ok.2
  rw [mem_domain]
  constructor
  · intro j
    refine Fin.addCases (fun i => ?_) (fun t _ => permits_slack G _ t) j
    rw [permits_ordinary,word,starSlots_ordinary,decide_eq_true_eq]
    exact good.incident _ _ ha i
  · have eq : (∑ i, bit (decide (i ∈ (side a).val))) = ((side a).val.card : ℚ) := by
      simp [bit]
    rw [Fin.sum_univ_add,Fin.sum_univ_two]
    simp only [word,starSlots_ordinary,starSlots_slack]
    change (∑ i, bit (decide (i ∈ (side a).val))) + _ = _
    rw [eq]
    simpa using good.tight _ _ ha

noncomputable def credit (M : Word m) (w : Vec m) (P : Law (Fin n) (Star m) k)
    (p : Fin (gates n)) : ℚ :=
  ∑ a, P.mass {(((site n).symm p).2,a)} *
    (scores G w p (word p a) - scores G w p (assign G (G.double M) p))

theorem credit_eq (M : Word m) (w : Vec m) (P : Law (Fin n) (Star m) k)
    (test : StarTest n m) (p : Fin (gates n)) :
    credit G M w P p =
      ∑ i, if owner G i = p then w i * gain (G.starSpec test) M P.mass i else 0 := by
  unfold credit
  simp only [score_eq,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hp : owner G i = p
  · subst p
    have old : assign G (G.double M) (owner G i) (Fin.castAdd 2 i) = M i := by
      change read G (assign G (G.double M)) i = M i
      rw [read_assign,first_double]
    simp only [ite_true,old,Query.gain,mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [word,owner,Equiv.symm_apply_apply,starSlots_ordinary, Bool.false_eq_true,
      ↓reduceIte,starSpec]
    ring
  · simp [hp]

theorem total_credit (M : Word m) (w : Vec m) (P : Law (Fin n) (Star m) k)
    (test : StarTest n m) :
    ∑ p, credit G M w P p = dot w (gain (G.starSpec test) M P.mass) := by
  simp only [credit_eq G M w P test]
  rw [sum_comm]
  simp [dot]

end TriangleFree.Graph.Ordinary

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarProbe
public import TriangleFree.SignStar
public import TriangleFree.DoubleMarginal

@[expose] public section

/-! On positive transcripts the sign labels give opposite wire moments
and exact balance at each of the two gates of a vertex. -/
namespace TriangleFree.Graph
open TriangleFree.Dual Query DoubleWord Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m}

theorem signed_labels (hm : G.Feasible M) (k : ℕ) :
    G.Labels M k (G.signOK (G.double M)) := by
  intro B hB _ _
  obtain ⟨tags,legal⟩ := G.signOK_encode (G.double_feasible hm) hB
  exact ⟨tags,fun s _ r => legal s r⟩

namespace Ordinary
noncomputable def signal (M : Word m) (p : Fin (gates n)) (a : Star m) (i : Fin (m+2)) : ℚ :=
  G.readSign (G.double M) ((site n).symm p).2 a ((site n).symm p).1 i

variable {G} {s : Finset (Fin n × Star m)} {p : Fin (gates n)} {a : Star m}

theorem signal_balance (h : G.signOK (G.double M) s) (ha : (((site n).symm p).2,a) ∈ s) :
    ∑ i, signal G M p a i = 0 := by
  unfold signal
  exact_mod_cast h.balance _ _ ha ((site n).symm p).1

theorem signal_size (h : G.signOK (G.double M) s) (ha : (((site n).symm p).2,a) ∈ s)
    (i : Fin (m+2)) :
    |signal G M p a i| = |diff (assign G (G.double M) p) (word p a) i| := by
  let x := (site n).symm p
  let B := G.double M
  change |(G.readSign B x.2 a x.1 i : ℚ)| =
    |bit (starSlots a x.1 i) - bit (G.slots B x.1 x.2 i)|
  by_cases eq : G.slots B x.1 x.2 i = starSlots a x.1 i
  · rw [h.off _ _ ha _ _ eq,eq]
    simp
  have one : |bit (starSlots a x.1 i) - bit (G.slots B x.1 x.2 i)| = 1 := by
    revert eq
    cases G.slots B x.1 x.2 i <;> cases starSlots a x.1 i <;> norm_num [bit]
  rw [one]
  rcases h.active _ _ ha _ _ eq with e | e <;> rw [e] <;> norm_num

theorem signal_pair_at (hm : G.Feasible M) (ok : G.starOK s) (h : G.signOK (G.double M) s)
    (coh : Coherent s) (x : DSite n) (i : Fin (m+2)) (a c : Star m)
    (ha : (x.2,a) ∈ s) (hc : ((other G x i).2,c) ∈ s) :
    G.readSign (G.double M) (other G x i).2 c (other G x i).1 i =
      -G.readSign (G.double M) x.2 a x.1 i := by
  rcases x with ⟨b,v⟩
  revert hc
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · simp only [other, Fin.append_left]
    by_cases left : v = (G.edge j).1
    · subst v
      rw [Equiv.swap_apply_left]
      intro hc
      rw [h.ordinary b j a c ha hc,neg_neg]
    by_cases right : v = (G.edge j).2
    · subst v
      rw [Equiv.swap_apply_right]
      intro hc
      exact h.ordinary b j c a hc ha
    rw [Equiv.swap_apply_of_ne_of_ne left right]
    intro hc
    have eq := coh v a c ha hc
    subst c
    have hx : ¬permits G (b,v) (Fin.castAdd 2 j) := by
      rw [permits_ordinary]
      exact fun he => he.elim (Ne.symm left) (Ne.symm right)
    have old := ((mem_domain G _ _).mp
      (assign_mem G (G.double_feasible hm) (site n (b,v)))).1 (Fin.castAdd 2 j)
    have new := ((mem_domain G _ _).mp
      (word_valid G (site n (b,v)) a ok (by simpa using ha))).1 (Fin.castAdd 2 j)
    simp only [assign,word,Equiv.symm_apply_apply] at old new
    have zero := h.off v a ha b (Fin.castAdd 2 j)
      ((Bool.eq_false_iff.mpr (mt old hx)).trans (Bool.eq_false_iff.mpr (mt new hx)).symm)
    rw [zero,neg_zero]
  · simp only [other, Fin.append_right]
    intro hc
    have eq := coh v a c ha hc
    subst c
    cases b
    · simp [h.slack v a ha t]
    · exact h.slack v a ha t

variable {P : Law (Fin n) (Star m) k} {test : StarTest n m}

noncomputable def observe (hm : G.Feasible M) (hk : 3 ≤ k)
    (sound : Sound (G.starSpec test) P)
    (signed : ∀ s, test s → G.signOK (G.double M) s) :
    Observations (wires G) (Fin (gates n)) (Star m) := by
  refine Probe.gateObservations (wires G) P ask depth hk (signal G M) ?_ ?_
  · intro s hs hp q a c ha hc
    have legal := sound s hs hp
    have seen := answer hc
    simp only [signal,wires,Equiv.symm_apply_apply] at seen ⊢
    rw [← Int.cast_neg]
    exact congrArg (Int.cast : ℤ → ℚ) (signal_pair_at hm legal.1 (signed _ legal.2)
      (P.coherent_positive hs hp) _ _ a c (answer ha) seen)
  · intro s hs hp p a ha
    exact signal_balance (signed s (sound s hs hp).2) (answer ha)

end Ordinary
end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarLift
public import TriangleFree.DoubleCover
public import TriangleFree.Deletion

@[expose] public section

/-! A small set of vertex answers determines a feasible restriction
of a matching. This suffices for objectives of small support, including
all the triangle and single-edge inequalities. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m} {test : StarTest n m}

def Sparse (k : ℕ) (w : Vec m) : Prop :=
  ∃ C : Finset (Fin n), C.card < k ∧
    ∀ i, w i ≠ 0 → (G.edge i).1 ∈ C ∨ (G.edge i).2 ∈ C

variable {P : Law (Fin n) (Star m) k} {s : Finset (Fin n × Star m)}
    (sound : Sound (G.starSpec test) P) (hs : s.card < k)
include sound hs

theorem report_agree (v : Fin n) (a : Star m) (pos : 0 < P.mass (insert (v,a) s))
    (i : Fin m) (hi : (G.edge i).1 = v ∨ (G.edge i).2 = v)
    (h : reported s i = true) : i ∈ a.1.val := by
  have le : (insert (v,a) s).card ≤ k := (card_insert_le _ _).trans hs
  have ok := (sound _ le pos).1.1
  obtain ⟨u,b,hb,j⟩ := (reported_iff i).mp h
  have mem : (u,b) ∈ insert (v,a) s := mem_insert_of_mem hb
  exact (ok.consensus (P.coherent_positive le pos) i mem (mem_insert_self ..)
    (ok.incident u b mem i j) hi).mp j

theorem report_ok (pos : 0 < P.mass s) : G.Feasible (reported s) := by
  constructor
  · intro v
    obtain ⟨a,pa⟩ := P.positive_answer hs pos v
    have sub : G.starEdges (reported s) v ⊆ a.1.val := by
      intro i hi
      obtain ⟨inc,sel⟩ := (G.mem_starEdges _ _ i).mp hi
      exact G.report_agree sound hs v a pa i inc sel
    rw [← card_starEdges]
    exact_mod_cast (card_le_card sub).trans a.1.property
  · intro i j l ht hi hj
    obtain ⟨u,a,ha,ia⟩ := (reported_iff i).mp hi
    obtain ⟨v,b,hb,jb⟩ := (reported_iff j).mp hj
    apply Bool.eq_false_iff.mpr
    intro hl
    obtain ⟨z,c,hc,lc⟩ := (reported_iff l).mp hl
    exact (sound _ hs.le pos).1.1.avoid i j l ht u a v b z c ha hb hc ia jb lc

omit hs in
theorem sparse_law {w : Vec m} (best : Best G.family w M) (small : G.Sparse k w) :
    dot w (gain (G.starSpec test) M P.mass) ≤ 0 := by
  obtain ⟨C,size,cover⟩ := small
  let D : Spec (Fin n) (Star m) m :=
    { G.starSpec test with pick := fun i a => (if w i = 0 then false else (G.starSpec test).pick i a) }
  have eq : dot w (gain (G.starSpec test) M P.mass) = dot w (gain D M P.mass) := by
    apply sum_congr rfl
    intro i _
    by_cases hz : w i = 0
    · simp [hz]
    · simp [D,gain,hz]
  rw [eq]
  have det : ∀ t : Finset (Fin n × Star m), t.card < k → 0 < P.mass t →
      (∀ v ∈ C, ∃ a, (v,a) ∈ t) → ∃ N ∈ G.family, ∀ i a,
        0 < P.mass (insert (D.read i,a) t) → D.pick i a = N i := by
    intro t ht pos rep
    let N := fun i => if w i = 0 then false else reported t i
    have good : G.Feasible N := G.feasible_downward (G.report_ok sound ht pos)
      (by intro i h; unfold N at h; split at h <;> first | contradiction | exact h)
    refine ⟨N,(G.mem_family _).mpr good,fun i a hp => ?_⟩
    by_cases hi : w i = 0
    · simp [D,N,hi]
    simp only [D,N,starSpec,hi,↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    refine ⟨fun ha => ?_,G.report_agree sound ht _ a hp i (Or.inl rfl)⟩
    have meet : ∃ v b, (v,b) ∈ t ∧ ((G.edge i).1 = v ∨ (G.edge i).2 = v) := by
      rcases cover i hi with h | h
      · obtain ⟨b,hb⟩ := rep _ h
        exact ⟨_,_,hb,.inl rfl⟩
      · obtain ⟨b,hb⟩ := rep _ h
        exact ⟨_,_,hb,.inr rfl⟩
    obtain ⟨v,b,hb,inc⟩ := meet
    have le : (insert (D.read i,a) t).card ≤ k := (card_insert_le _ _).trans ht
    have ok := (sound _ le hp).1.1
    exact (reported_iff i).mpr ⟨_,_,hb,(ok.consensus (P.coherent_positive le hp) i
      (mem_insert_self ..) (mem_insert_of_mem hb) (.inl rfl) inc).mp ha⟩
  obtain ⟨μ,nn,_,h⟩ := P.gain_mix D best.1 C size det
  rw [h,dot_mix]
  refine sum_nonpos fun X hx => mul_nonpos_of_nonneg_of_nonpos (nn X hx) ?_
  rw [dot_diff]
  exact sub_nonpos.mpr (best.2 X hx)

end TriangleFree.Graph

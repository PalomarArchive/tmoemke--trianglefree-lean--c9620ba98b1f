-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarSignals
public import TriangleFree.ProbeWitness
public import TriangleFree.CreditBound
public import TriangleFree.DoubleCover

@[expose] public section

/-! The L65 comparison is instantiated with an actual graph, unbounded
degree and one read per gate. This is the branch in which relaxing all
prohibitions does not increase the objective. -/
namespace TriangleFree.Graph
open TriangleFree.Dual Query DoubleWord Finset
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {test : StarTest n m}
    {P : Law (Fin n) (Star m) k} {w : Vec m}

namespace Ordinary

theorem witness (hm : G.Feasible M) (hk : 3 ≤ k)
    (sound : Sound (G.starSpec test) P)
    (signed : ∀ s, test s → G.signOK (G.double M) s)
    (w : Vec m) (p : Fin (gates n)) :
    (observe hm hk sound signed).Witness (domain G) (assign G (G.double M)) (scores G w)
      (credit G M w P) p := by
  let R := observe hm hk sound signed
  have mass (a : Star m) : R.mass p a = P.mass {(((site n).symm p).2,a)} := observed P p a
  have facts (a : Star m) (ha : 0 < R.mass p a) :
      G.starOK {(((site n).symm p).2,a)} ∧
      G.signOK (G.double M) {(((site n).symm p).2,a)} := by
    rw [mass] at ha
    have h := sound {(((site n).symm p).2,a)} (by rw [card_singleton]; omega) ha
    exact ⟨h.1,signed _ h.2⟩
  have seen (i : Fin (m+2)) : (p,i) ∈ R.visible p :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  refine R.twoWitness seen _ (mem_domain G p) (prices G w p) (fun _ => rfl)
    (assign_mem G (G.double_feasible hm) p) (word p)
    (fun a ha => word_valid G p a (facts a ha).1 (mem_singleton_self _)) ?_ ?_ ?_
  · intro a ha
    exact signal_balance (p := p) (a := a) (facts a ha).2 (mem_singleton_self _)
  · intro a ha i
    exact signal_size (p := p) (a := a) (facts a ha).2 (mem_singleton_self _) i
  · simp only [credit,mass,le_refl]

theorem law_bound (hm : G.Feasible M) (hk : 3 ≤ k)
    (sound : Sound (G.starSpec test) P)
    (signed : ∀ s, test s → G.signOK (G.double M) s) (opt : Unrestricted G M w) :
    dot w (Query.gain (G.starSpec test) M P.mass) ≤ 0 := by
  by_cases zero : n = 0
  · subst n
    exact le_of_eq (sum_eq_zero fun i _ => Fin.elim0 (G.edge i).1)
  let : Nonempty (Fin (gates n)) := ⟨site n (false,⟨0,Nat.pos_of_ne_zero zero⟩)⟩
  have feas := assign_feasible G (G.double_feasible hm)
  have ex := exchange G w
  rw [← total_credit G M w P test]
  exact (observe hm hk sound signed).bound ex
    (Search.resolve_of_continuation ex feas (Search.finish_after_first ex feas))
    feas (optimal G opt) (fun v => Or.inl (witness hm hk sound signed w v))

theorem cone_bound (hm : G.Feasible M) (hk : 3 ≤ k)
    (signed : ∀ s, test s → G.signOK (G.double M) s) (opt : Unrestricted G M w)
    {y : Vec m} (hy : G.cone M (G.starLift M k test) y) : dot w y ≤ 0 :=
  Query.bound (D := G.starSpec test) (by omega : 0 < k) (fun _ sound => law_bound hm hk sound signed opt) hy.2

end Ordinary

noncomputable def signedLift (G : Graph n m) (k : ℕ) (M : Word m) :=
  G.starLift M k (G.signOK (G.double M))

theorem signed_extends (hm : G.Feasible M) (hk : 0 < k) :
    (G.signedLift k M).Extends G.family M :=
  G.star_extends hm hk (G.signed_labels hm k)

theorem signed_cover (hm : G.Feasible M) (C : Finset (Fin n))
    (cover : ∀ i, (G.edge i).1 ∈ C ∨ (G.edge i).2 ∈ C) (small : C.card < k) :
    G.Conditions M (G.signedLift k M) := by
  have hk : 0 < k := by omega
  refine ⟨signed_extends hm hk,fun w best _ _ _ hy => ?_⟩
  exact Query.bound (D := G.starSpec (G.signOK (G.double M))) hk
    (fun P sound => G.cover_bound C cover small P sound w best) hy.2

theorem signed_triangle_free (hm : G.Feasible M) (hk : 3 ≤ k)
    (free : ∀ i j l, ¬ G.Triangle i j l) : G.Conditions M (G.signedLift k M) := by
  refine ⟨signed_extends hm (by omega),fun w best _ _ y hy => ?_⟩
  exact Ordinary.cone_bound (test := G.signOK (G.double M)) hm hk (fun _ h => h)
    (fun X deg => best.2 X ((G.mem_family X).mpr
      ⟨deg,fun i j l tri => (free i j l tri).elim⟩)) hy

theorem signed_all (hm : G.Feasible M) (hn : n < k) :
    Exact G.family M (G.cone M (G.signedLift k M)) :=
  exact_at ((G.mem_family _).mpr hm)
    (signed_cover hm univ (fun _ => .inl (mem_univ _)) (by simpa using hn))

end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubTraffic

@[expose] public section

/-! Regroup the charges of the paired arguments by tree edge.
Injectivity on actual hits ensures that no page is paid for twice on
one edge. Uncharged pairs contribute zero. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m}

def hitPrice (D : G.Page → ℚ) : Option (Fin m × G.Page) → ℚ
  | none => 0
  | some (_,K) => D K

theorem hit_sum {ι : Type} [DecidableEq ι] (C : Finset (ι × ι))
    (path : ι × ι → Finset (Fin m)) (E : Finset (Fin m))
    (complete : Fin m → Finset G.Page) (D : G.Page → ℚ)
    (hit : ι × ι → Option (Fin m × G.Page))
    (ok : ∀ q ∈ C, ∀ e K, hit q = some (e,K) → e ∈ E ∧ e ∈ path q ∧ K ∈ complete e)
    (inj : ∀ q ∈ C, ∀ r ∈ C, ∀ e K, hit q = some (e,K) → hit r = some (e,K) → q = r) :
    ∃ U : Fin m → Finset G.Page,
      (∀ e ∈ E, U e ⊆ complete e ∧ (U e).card ≤ traffic C path e) ∧
      (∑ q ∈ C, hitPrice D (hit q)) = ∑ e ∈ E, ∑ K ∈ U e, D K := by
  classical
  let U := fun e => (complete e).filter fun K => ∃ q ∈ C, hit q = some (e,K)
  let F := fun e => C.filter fun q => ∃ K, hit q = some (e,K)
  have bij (e : Fin m) : (U e).card ≤ traffic C path e ∧
      (∑ q ∈ F e, hitPrice D (hit q)) = ∑ K ∈ U e, D K := by
    have sel : ∀ q ∈ F e, ∃ K, hit q = some (e,K) := fun _ h => (mem_filter.mp h).2
    choose tag eq using sel
    have mem (q) (h : q ∈ F e) : tag q h ∈ U e := by
      have hq := (mem_filter.mp h).1
      exact mem_filter.mpr ⟨(ok q hq e _ (eq q h)).2.2,q,hq,eq q h⟩
    have one (q) (h : q ∈ F e) (r) (g : r ∈ F e) (same : tag q h = tag r g) : q = r :=
      inj q (mem_filter.mp h).1 r (mem_filter.mp g).1 e _ (eq q h) (by rw [same,eq r g])
    have onto (K) (h : K ∈ U e) : ∃ q, ∃ hq : q ∈ F e, tag q hq = K := by
      obtain ⟨q,hq,hk⟩ := (mem_filter.mp h).2
      have qf : q ∈ F e := mem_filter.mpr ⟨hq,K,hk⟩
      exact ⟨q,qf,(Prod.mk.inj (Option.some.inj ((eq q qf).symm.trans hk))).2⟩
    constructor
    · rw [← card_bij tag mem one onto]
      apply card_le_card
      intro q hq
      have h := (mem_filter.mp hq).1
      exact mem_filter.mpr ⟨h,(ok q h e _ (eq q hq)).2.1⟩
    · exact sum_bij tag mem one onto (fun q h => by rw [eq q h,hitPrice])
  refine ⟨U,fun e _ => ⟨filter_subset _ _,(bij e).1⟩,?_⟩
  rw [← sum_congr (rfl : E = E) (fun e _ => (bij e).2)]
  simp only [F,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  cases eq : hit q with
  | none => simp [hitPrice]
  | some z =>
    obtain ⟨e,K⟩ := z
    rw [sum_eq_single_of_mem e (ok q hq e K eq).1]
    · simp
    · intro f _ ne
      simp [Ne.symm ne]

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.QueryMatrix
public import TriangleFree.Optimization

@[expose] public section

/-! Point masses give the forward map. In the other direction it suffices
to compare sound normalized local laws against covered objectives. -/
namespace TriangleFree.Query
open Finset
variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
  {n k m : ℕ} {D : Spec V A m} {M : Word m}

def Reports (f : V → A) (s : Finset (V × A)) : Prop :=
  ∀ v a, (v,a) ∈ s → f v = a

noncomputable def atom (f : V → A) (s : Finset (V × A)) : ℚ := by
  classical
  exact if Reports f s then 1 else 0

omit [Fintype V] [Fintype A] in
theorem reports_insert (f : V → A) (s : Finset (V × A)) (v : V) (a : A) :
    Reports f (insert (v,a) s) ↔ f v = a ∧ Reports f s := by
  constructor
  · intro h
    exact ⟨h _ _ (mem_insert_self ..),fun i x hx => h _ _ (mem_insert_of_mem hx)⟩
  · rintro ⟨rfl,h⟩ i x hx
    rcases mem_insert.mp hx with eq | inside
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rfl
    · exact h _ _ inside

omit [Fintype V] in
theorem atom_weights (f : V → A) (ok : ∀ s, s.card ≤ k → Reports f s → D.allow s) :
    Weights D k (atom f) := by
  classical
  constructor
  · intro s _
    unfold atom
    split <;> norm_num
  · intro s hs hp
    have r : Reports f s := by
      by_contra hn
      simp [atom, hn] at hp
    exact ⟨fun v a b ha hb => (r v a ha).symm.trans (r v b hb),ok s hs r⟩
  · intro s _ v
    by_cases hr : Reports f s <;> simp [atom, reports_insert, hr]

omit [Fintype V] in
theorem gain_atom (D : Spec V A m) (M : Word m) (f : V → A) :
    gain D M (atom f) = diff M (fun i => D.pick i (f (D.read i))) := by
  have empty : Reports f ∅ := by simp [Reports]
  have eq (v : V) (a : A) : Reports f {(v,a)} ↔ f v = a := by
    simpa [empty] using reports_insert f ∅ v a
  funext i
  simp [gain,diff,atom,eq]

theorem point (hk : 0 < k) (f : V → A)
    (ok : ∀ s, s.card ≤ k → Reports f s → D.allow s)
    {N : Word m} (out : ∀ i, D.pick i (f (D.read i)) = N i) :
    (D.matrix M k).Projects (diff M N) := by
  apply (projects_iff _ _ k hk _).mpr
  exact ⟨_,atom_weights f ok,by rw [gain_atom,funext out]⟩

theorem bound {w y : Vec m} (hk : 0 < k)
    (test : ∀ P : Law V A k, Sound D P → dot w (gain D M P.mass) ≤ 0)
    (hy : (D.matrix M k).Projects y) : dot w y ≤ 0 := by
  rcases normalized hk hy with rfl | ⟨t,P,pos,sound,rfl⟩
  · simp [dot]
  · have eq (z : Vec m) : dot w (t • z) = t * dot w z := by
      simp [dot, mul_sum, mul_left_comm]
    rw [eq]
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (test P sound)

theorem exact_of_bound {G : Graph n m} (hm : G.Feasible M) (hk : 0 < k)
    (ext : (D.matrix M k).Extends G.family M)
    (test : ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
      ∀ P : Law V A k, Sound D P → dot w (gain D M P.mass) ≤ 0) :
    Exact G.family M (G.cone M (D.matrix M k)) :=
  exact_at ((G.mem_family _).mpr hm) ⟨ext,fun _ best cov pos _ hy =>
    bound hk (test _ best cov pos) hy.2⟩

end TriangleFree.Query

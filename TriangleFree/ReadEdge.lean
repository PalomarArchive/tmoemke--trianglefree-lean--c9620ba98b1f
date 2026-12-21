-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadJoint

@[expose] public section

/-! Reading either endpoint in a chart recovers the prescribed edge
marginal, even when the marginal itself reads the opposite endpoint. -/
namespace TriangleFree.Graph
open Query Query.Probe Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m}
    {U V : Finset (Fin n)} {L : Law (Fin n) (Star m) k}

theorem chart_edge (hm : G.Feasible M) (sound : Sound (G.starSpec (G.Screen M)) L)
    (hk : 462 ≤ k) (left : 77 * U.card + 25 * V.card ≤ 154) (i : Fin m)
    (hit : (G.edge i).1 ∈ U ∪ V ∨ (G.edge i).2 ∈ U ∪ V) :
    (G.chart M U V 154).act (fun s => bit (reported s i) - bit (M i)) L.mass ∅ =
      gain (G.starSpec (G.Screen M)) M L.mass i := by
  let direct : Probe (Fin n) (Star m) (Star m) := .ask (G.edge i).1 Probe.done
  have depth : direct.Within 154 := fun _ => trivial
  change _ = direct.act (fun a => bit (decide (i ∈ a.1.val)) - bit (M i)) L.mass ∅
  apply after_record L (by simp) (G.chart_depth ..) depth (by omega)
  intro z hz pos s a rs ra
  have c := G.chart_complete hm sound (by omega) pos (by omega) rs
  have coh := L.coherent_positive (by omega) pos
  have ok := (sound z (by omega) pos).1.1
  obtain ⟨b,hb,eq⟩ := ra
  change b = a at eq
  subst b
  have val : reported s i = decide (i ∈ a.1.val) := by
    rw [Bool.eq_iff_iff,reported_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨v,b,hv,t⟩
      exact (ok.consensus coh i (c.inside hv) hb (ok.incident v b (c.inside hv) i t) (.inl rfl)).mp t
    intro t
    obtain ⟨v,hv,inc⟩ : ∃ v ∈ U ∪ V, (G.edge i).1 = v ∨ (G.edge i).2 = v := by
      rcases hit with h|h
      · exact ⟨_,h,.inl rfl⟩
      exact ⟨_,h,.inr rfl⟩
    have mem : v ∈ G.centers M (reported s) U V := mem_union_left _ hv
    obtain ⟨b,h⟩ := c.closed v (G.in_region mem (mem_insert_self ..))
    exact ⟨v,b,h,(ok.consensus coh i hb (c.inside h) (.inl rfl) inc).mp t⟩
  rw [val]

end TriangleFree.Graph

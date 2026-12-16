-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarObstruction
public import TriangleFree.StarSlack
public import TriangleFree.ForestRoot

@[expose] public section

/-! The precise obstruction to the fixed-budget argument, and unconditional
geometry when the budget may grow with the number of vertices. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m}

/-- The same objective and the same law meet all conclusions. The
indispensable family may be chosen before inspecting that law. -/
theorem critical_witness (hm : G.Feasible M) (hk : 3 ≤ k)
    (fails : ¬ Exact G.family M (G.cone M (G.system k M))) :
    ∃ (w : Vec m) (T : Finset G.Page), G.Critical k M w ∧
      T.Nonempty ∧ (Forest.Model.mk (vacuous n) T w).Ready ∧
      (Forest.Model.mk (vacuous n) T w).opt 0 = value w M ∧
      (∀ K ∈ T, ∀ e ∈ K.val, 0 < (Forest.Model.mk (vacuous n) T w).gain K ∧
         (Forest.Model.mk (vacuous n) T w).gain K ≤ w e) ∧
      (∀ i j l, G.Triangle i j l → ∃ Z ∈ ties G.family M w,
        bit (Z i) + bit (Z j) + bit (Z l) < 2) ∧
      (¬ G.Narrow k w) ∧
      (∀ C : Finset (Fin n), C.card < k → ∃ i, 0 < w i ∧
        (G.edge i).1 ∉ C ∧ (G.edge i).2 ∉ C) ∧
      (∃ X, (∀ v, G.degree X v ≤ 2) ∧ value w M < value w X) ∧
      ∃ P : Law (Fin n) (Star m) k, Sound (G.starSpec (G.Screen M)) P ∧
        0 < dot w (gain (G.starSpec (G.Screen M)) M P.mass) := by
  obtain ⟨w,P,h,sound,pos⟩ :=
    not_not.mp (mt (G.exact_iff_no_violation hm hk).mpr fails)
  obtain ⟨T,nonempty,ready,eq,_⟩ := h.pages
  refine ⟨w,T,h,nonempty,ready,eq,?_,fun _ _ _ tri => h.triangle_slack hk tri,
    h.wide.1,h.wide.2,h.unrestricted_gap,P,sound,pos⟩
  intro K hK e he
  have g := ready.strict K hK
  exact ⟨g,Forest.Model.gain_le_edge _ g he⟩

theorem system_complete (hm : G.Feasible M) (hk : 0 < k) (enough : n ≤ k) :
    G.Conditions M (G.system k M) := by
  by_cases hn : n = 0
  · exact G.system_all hm (by omega)
  let v : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  refine G.system_cover hm (univ.erase v) (fun i => ?_) ?_
  · by_cases eq : (G.edge i).1 = v
    · exact .inr (mem_erase.mpr ⟨fun h => (G.ordered i).ne (eq.trans h.symm),mem_univ _⟩)
    · exact .inl (mem_erase.mpr ⟨eq,mem_univ _⟩)
  · rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin]
    omega

/-- Conditions can be discharged without any geometry hypothesis in
these three regimes. The third is exponential in general. -/
theorem system_conditions (hm : G.Feasible M) (hk : 0 < k)
    (regime : (3 ≤ k ∧ ∀ i j l, ¬ G.Triangle i j l) ∨ G.WidthBelow k ∨ n ≤ k) :
    G.Conditions M (G.system k M) := by
  rcases regime with free|width|all
  · exact G.system_free hm free.1 free.2
  · exact G.system_width hm hk width
  · exact G.system_complete hm hk all

theorem system_matching (w : Vec m) (solve : Solver m) (hk : 0 < k)
    (regime : (3 ≤ k ∧ ∀ i j l, ¬ G.Triangle i j l) ∨ G.WidthBelow k ∨ n ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) w (solve X)) :
    Best G.family w (optimize solve emptyWord (rounds m)) :=
  best_matching G w (G.system k) solve
    (fun X h => G.system_conditions ((G.mem_family X).mp h) hk regime) lp

theorem system_factor (w : Vec m) (solve : Solver m) (hk : 0 < k)
    (regime : (3 ≤ k ∧ ∀ i j l, ¬ G.Triangle i j l) ∨ G.WidthBelow k ∨ n ≤ k)
    (lp : ∀ X ∈ G.family, Correct X (G.cone X (G.system k X)) (G.factorWeights w) (solve X)) :
    let X := optimize solve emptyWord (rounds m)
    (G.Factor X ∧ ∀ N, G.Factor N → value w N ≤ value w X) ∨ ¬ ∃ N, G.Factor N :=
  G.best_factor_or_infeasible (G.system_matching _ solve hk regime lp)

end TriangleFree.Graph

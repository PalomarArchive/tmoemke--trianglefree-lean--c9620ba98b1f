-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestModel

@[expose] public section

/-! Drop redundant prohibitions while fixing the objective. All original
optima remain optimal. Minimality supplies a strict witness at every page. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β)

def relax (K : G.Page) : Model G β := {P with T := P.T.erase K}

variable [Fintype β]

noncomputable def gain (K : G.Page) : ℚ := (P.relax K).opt 0 - P.opt 0

def Indispensable : Prop := ∀ K ∈ P.T, 0 < P.gain K

theorem gain_witness {K : G.Page} (h : 0 < P.gain K) :
    ∃ x, (P.relax K).Valid 0 x ∧ P.pay x = P.opt 0 + P.gain K ∧
      ∀ e ∈ K.val, x.1 e = true := by
  obtain ⟨x,hx,hpay⟩ := (P.relax K).opt_exists 0 (fun _ => by simp)
  have heq : P.pay x = P.opt 0 + P.gain K := by
    change P.pay x = _ at hpay
    unfold gain
    linarith
  refine ⟨x,hx,heq,?_⟩
  by_contra hn
  have bad : P.Valid 0 x := by
    refine ⟨?_,hx.2⟩
    intro L hL
    by_cases hl : L = K
    · exact hl.symm ▸ hn
    · exact hx.1 L (Finset.mem_erase.mpr ⟨hl,hL⟩)
  linarith [P.pay_le bad]

theorem minimal_pages :
    ∃ T ⊆ P.T, ({P with T := T} : Model G β).opt 0 = P.opt 0 ∧
      ({P with T := T} : Model G β).Indispensable := by
  classical
  let S := P.T.powerset.filter fun T => ({P with T := T} : Model G β).opt 0 ≤ P.opt 0
  have hS : P.T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), le_rfl⟩
  obtain ⟨T,ht,hmin⟩ := S.exists_min_image Finset.card ⟨_,hS⟩
  obtain ⟨sub,le⟩ := Finset.mem_filter.mp ht
  have ht' := Finset.mem_powerset.mp sub
  let Q : Model G β := {P with T := T}
  have eq : Q.opt 0 = P.opt 0 := by
    apply le_antisymm le
    obtain ⟨x,hx,hpay⟩ := P.opt_exists 0 (fun _ => by simp)
    rw [← hpay]
    exact Q.pay_le (x := x) ⟨fun K hk => hx.1 K (ht' hk),hx.2⟩
  refine ⟨T,ht',eq,?_⟩
  intro K hk
  apply sub_pos.mpr
  rw [show ({P with T := T} : Model G β).opt 0 = P.opt 0 from eq]
  by_contra! h
  have he : T.erase K ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) ht'),h⟩
  exact (Finset.card_erase_lt_of_mem hk).not_ge (hmin _ he)

noncomputable def initial (G : Graph n m) (w : Vec m) : Model G Unit :=
  ⟨vacuous n, Finset.univ, w⟩

theorem initial_opt {w : Vec m} {M : Word m} (hw : Best G.family w M) :
    (initial G w).opt 0 = value w M := by
  obtain ⟨⟨X,b⟩,hx,he⟩ := (initial G w).opt_exists 0 (fun _ => by simp)
  have incl : X ∈ G.family := (G.mem_family _).mpr
    ((G.feasible_iff_avoids X).mpr ⟨hx.2,hx.1⟩)
  obtain ⟨hm,ha⟩ := (G.feasible_iff_avoids _).mp ((G.mem_family _).mp hw.1)
  have hl := (initial G w).pay_le (x := (M,())) (r := 0) ⟨ha,hm⟩
  change value w X + 0 = _ at he
  change value w M + 0 ≤ _ at hl
  linarith [hw.2 X incl]

theorem minimize_graph {w : Vec m} {M : Word m} (hw : Best G.family w M) :
    ∃ T : Finset G.Page, (Model.mk (vacuous n) T w).opt 0 = value w M ∧
      (Model.mk (vacuous n) T w).Indispensable ∧
      ∀ X ∈ ties G.family M w, (Model.mk (vacuous n) T w).Valid 0 (X,()) ∧
        (Model.mk (vacuous n) T w).pay (X,()) = (Model.mk (vacuous n) T w).opt 0 := by
  obtain ⟨T,_,he,hi⟩ := (initial G w).minimal_pages
  have eq : (Model.mk (vacuous n) T w).opt 0 = value w M := he.trans (initial_opt hw)
  refine ⟨T,eq,hi,fun X hx => ?_⟩
  obtain ⟨hs,hx⟩ := (mem_ties _ _ _ _).mp hx
  obtain ⟨ha,hb⟩ := (G.feasible_iff_avoids X).mp ((G.mem_family _).mp hs)
  refine ⟨⟨fun K _ => hb K (Finset.mem_univ _),ha⟩, ?_⟩
  change value w X + 0 = _
  rw [eq, hx, add_zero]

end TriangleFree.Forest.Model

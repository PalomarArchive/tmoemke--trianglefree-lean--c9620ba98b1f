-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeSurvey
public import TriangleFree.WireTreeGain

@[expose] public section

/-! A choice using just the neighborhoods on a page always gives
an admissible allocation on feasible answers. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k}
    {x : Transcript n k} {edge : Fin m → Fin k} {K : H.Page}
    {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}

def freeChoice (P : Model H β) (T : Finset (Fin n)) (X : Word m)
    (K : H.Page) (e : Fin m) : Prop :=
  e ∈ P.treeEdges T ∧ e ∈ K.val ∧ X e = false ∧ P.Thin T X e

theorem survey_freeChoice (P : Model H β) (T : Finset (Fin n))
    (same : ∀ i, H.edge i = G.edge (edge i)) (M : Word k) (ok : G.starOK x) (e : Fin m) :
    P.freeChoice T (K.survey edge (fun v => G.localStars M v.val x)) K e ↔
      P.freeChoice T (reported x ∘ edge) K e := by
  by_cases he : e ∈ K.val
  · rw [freeChoice,freeChoice,P.survey_thin T same M ok he,
      Page.survey_link same M ok (K.sites_of_mem he).1 (H.links_edge e)]
  simp [freeChoice,he]

noncomputable def thinRule (P : Model H β) (T : Finset (Fin n)) (edge : Fin m → Fin k) :
    PageRule H k :=
  fun K D => if h : ∃ e, P.freeChoice T (K.survey edge D) K e then h.choose
             else P.anchor T K

noncomputable def thinChoice (P : Model H β) (T : Finset (Fin n)) (G : Graph n k)
    (edge : Fin m → Fin k) (M : Word k) (x : Transcript n k) : H.Page → Fin m :=
  P.pageChoice T G M (P.thinRule T edge) x

theorem HubPlan.thinChoice_allocates (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (same : ∀ i, H.edge i = G.edge (edge i)) (M : Word k)
    (ok : G.starOK x) (cap : ∀ i, H.degree (reported x ∘ edge) i ≤ 2)
    (avoid : P.AvoidBundle T (reported x ∘ edge)) :
    P.Allocates T (reported x ∘ edge) (P.thinChoice T G edge M x) := by
  obtain ⟨r,hr⟩ := R.allocate l ev cap avoid
  intro K hk
  let D := fun v : ↥K.sites => G.localStars M v.val x
  have good : ∃ e, P.freeChoice T (K.survey edge D) K e :=
    ⟨r K,(P.survey_freeChoice T same M ok (r K)).mpr (hr K hk)⟩
  have choice : P.freeChoice T (reported x ∘ edge) K
      (proposed G M (P.thinRule T edge) x K) := by
    apply (P.survey_freeChoice T same M ok _).mp
    unfold proposed thinRule
    rw [dite_eq_left good]
    exact good.choose_spec
  unfold thinChoice pageChoice
  dsimp only
  rw [ite_eq_left ⟨choice.1,choice.2.1⟩]
  exact choice

end TriangleFree.Forest.Model

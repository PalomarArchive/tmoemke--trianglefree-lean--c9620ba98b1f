-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkPay

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

theorem darkChoice_local {Y : Word m} (pages : ∀ i ∈ K.val, N i = Y i)
    (thin : P.freeChoice T N K = P.freeChoice T Y K) :
    P.darkChoice T M N K = P.darkChoice T M Y K := by
  have vis : (∀ i ∈ K.val, tint M N i = true) ↔ (∀ i ∈ K.val, tint M Y i = true) :=
    forall_congr' fun i => forall_congr' fun h => by rw [tint,tint,pages i h]
  have eq : P.DarkCandidate T M N K = P.DarkCandidate T M Y K := by
    funext e
    by_cases h : e ∈ K.val
    · have eq' : (∀ f ∈ P.treeEdges T, f ∈ K.val → f ≠ e → N f = true) ↔
          (∀ f ∈ P.treeEdges T, f ∈ K.val → f ≠ e → Y f = true) :=
        forall_congr' fun f => forall_congr' fun _ => forall_congr' fun hf => by rw [pages f hf]
      simp only [DarkCandidate,eq',pages e h]
    simp [DarkCandidate,h]
  simp only [darkChoice,vis,wordChoice,thin,eq]

variable {k : ℕ} {H : Graph n k} {edge : Fin m → Fin k} {z : Transcript n k} {B : Word k}

noncomputable def darkRule (P : Model G β) (T : Finset (Fin n)) (M : Word m)
    (edge : Fin m → Fin k) : PageRule G k :=
  fun K D => P.darkChoice T M (K.survey edge D) K

theorem dark_rule_local (P : Model G β) (T : Finset (Fin n))
    (same : ∀ i, G.edge i = H.edge (edge i)) (M : Word m) (B : Word k)
    (ok : H.starOK z) (K : G.Page) :
    proposed H B (P.darkRule T M edge) z K = P.darkChoice T M (reported z ∘ edge) K := by
  apply darkChoice_local
  · intro i hi
    exact Page.survey_link same B ok (K.sites_of_mem hi).1 (G.links_edge i)
  exact funext fun _ => propext (P.survey_freeChoice T same B ok _)

theorem HubPlan.dark_rule_at (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (same : ∀ i, G.edge i = H.edge (edge i)) (ok : H.starOK z)
    (cap : ∀ i, G.degree (reported z ∘ edge) i ≤ 2)
    (avoid : P.AvoidBundle T (reported z ∘ edge)) (ch : K ∈ P.chords T (reported z ∘ edge)) :
    P.pageChoice T H B (P.darkRule T x.1 edge) z K = P.darkChoice T x.1 (reported z ∘ edge) K := by
  have alloc := R.thinChoice_allocates l ev same B ok cap avoid
  rw [← P.wordChoice_chart T same B ok] at alloc
  have good := R.dark_partners l ev hx px alloc K ch
  unfold pageChoice
  dsimp only
  rw [P.dark_rule_local T same _ B ok,ite_eq_left good]

end TriangleFree.Forest.Model

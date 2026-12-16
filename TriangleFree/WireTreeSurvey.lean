-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeChosen

@[expose] public section

/-! The three neighborhoods on a page recover every reported edge
incident with that page, including private spokes of either partner. -/
namespace TriangleFree.Graph
open Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k}
    {M : Word k} {x : Transcript n k} {K : H.Page}
    {edge : Fin m → Fin k} {j : Fin m} {i u : Fin n}

theorem Links.local_report {e : Fin k} (h : G.Links e i u) (M : Word k)
    (ok : G.starOK x) (on : reported x e = true) :
    reported (G.localStars M i x) e = true := by
  obtain ⟨w,a,wa,ea⟩ := (reported_iff e).mp on
  refine (reported_iff e).mpr ⟨w,a,mem_filter.mpr ⟨wa,?_⟩,ea⟩
  have ends : w = i ∨ w = u := by
    have inc := ok.1.incident w a wa e ea
    rcases h with l|l <;> simp only [l] at inc <;> grind
  change w ∈ G.around M (reported x) i
  rcases ends with rfl|rfl
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_union_left _ (G.mem_nearby.mpr (.inr (by rwa [h.paint]))))

noncomputable def Page.survey (K : H.Page) (edge : Fin m → Fin k)
    (D : ↥K.sites → Transcript n k) : Word m :=
  fun j => decide (∃ i, reported (D i) (edge j) = true)

theorem Page.survey_link (same : ∀ i, H.edge i = G.edge (edge i))
    (M : Word k) (ok : G.starOK x) (hi : i ∈ K.sites) (link : H.Links j i u) :
    K.survey edge (fun v => G.localStars M v.val x) j = (reported x ∘ edge) j := by
  apply Bool.eq_iff_iff.mpr
  rw [survey,decide_eq_true_eq]
  constructor
  · rintro ⟨v,on⟩
    obtain ⟨w,a,wa,ea⟩ := (reported_iff (edge j)).mp on
    exact (reported_iff (edge j)).mpr ⟨w,a,(mem_filter.mp wa).1,ea⟩
  intro on
  have h : G.Links (edge j) i u := by
    unfold Links at link ⊢
    rwa [← same]
  exact ⟨⟨i,hi⟩,h.local_report M ok on⟩

end TriangleFree.Graph

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x : Transcript n k} {edge : Fin m → Fin k} {K : H.Page} {e : Fin m}

omit [Fintype β] in
theorem survey_fan (P : Model H β) (T : Finset (Fin n)) (e : Fin m)
    (same : ∀ i, H.edge i = G.edge (edge i)) (M : Word k) (ok : G.starOK x)
    {i : Fin n} (hi : i ∈ K.sites) :
    P.fan T (K.survey edge (fun v => G.localStars M v.val x)) e i =
      P.fan T (reported x ∘ edge) e i := by
  ext L
  rw [mem_fan,mem_fan]
  constructor
  · rintro ⟨hl,w,out,u,f,g,F,on⟩
    exact ⟨hl,w,out,u,f,g,F,by rwa [← Page.survey_link same M ok hi F.H.symm]⟩
  rintro ⟨hl,w,out,u,f,g,F,on⟩
  exact ⟨hl,w,out,u,f,g,F,by rwa [Page.survey_link same M ok hi F.H.symm]⟩

omit [Fintype β] in
theorem survey_thin (P : Model H β) (T : Finset (Fin n))
    (same : ∀ i, H.edge i = G.edge (edge i)) (M : Word k) (ok : G.starOK x) (he : e ∈ K.val) :
    P.Thin T (K.survey edge (fun v => G.localStars M v.val x)) e ↔
      P.Thin T (reported x ∘ edge) e := by
  have hit {i u : Fin n} (l : H.Links e i u) : i ∈ K.sites := by
    obtain ⟨p,q⟩ := K.sites_of_mem he
    rcases l with h|h
    · simpa only [h] using p
    simpa only [h] using q
  exact forall_congr' fun i => forall_congr' fun u =>
    forall_congr' fun l => by rw [P.survey_fan T e same M ok (hit l)]

end TriangleFree.Forest.Model

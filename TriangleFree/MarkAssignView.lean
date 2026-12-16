-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkAssignChart

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    (P : Model H β) (T : Finset (Fin n)) {M : Word k}
    {x y z : Transcript n k} {edge : Fin m → Fin k} {K : H.Page}
    {v : Fin n} {U V : Finset (Fin n)} {W : TurnKey n k}

variable (same : ∀ i, H.edge i = G.edge (edge i))
    (read : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) (hW : W ∈ G.views M x v)
    (inside : ∀ i ∈ K.val, edge i ∈ W.1)

omit [Fintype β] in
theorem fan_agree {j : Fin n} (e : Fin m) {N N' : Word m}
    (eq : ∀ {i a}, H.Links i j a → N i = N' i) :
    P.fan T N e j = P.fan T N' e j := by
  ext L
  rw [mem_fan,mem_fan]
  constructor
  · rintro ⟨hl,w,out,u,f,g,F,on⟩
    exact ⟨hl,w,out,u,f,g,F,by rwa [← eq F.H.symm]⟩
  rintro ⟨hl,w,out,u,f,g,F,on⟩
  exact ⟨hl,w,out,u,f,g,F,by rwa [eq F.H.symm]⟩

include same read ok hv hW inside

omit [Fintype β] in
/-- The union mark at a hub accounts for all leaf spokes, even
ones that are not in the queried triangle component. -/
theorem mark_view (e : Fin m) {j : Fin n} (hj : j ∈ K.sites) :
    P.fan T (tint (M ∘ edge) (reported W.2 ∘ edge)) e j =
      P.fan T (tint (M ∘ edge) (reported x ∘ edge)) e j := by
  apply P.fan_agree
  intro i a h
  rw [tint,tint,view_link same read ok hv hW inside hj h]

theorem freeChoice_view :
    P.freeChoice T (reported W.2 ∘ edge) K = P.freeChoice T (reported x ∘ edge) K := by
  funext e
  apply propext
  by_cases he : e ∈ K.val
  · have eq := view_link same read ok hv hW inside (K.sites_of_mem he).1 (H.links_edge e)
    have thin : P.Thin T (reported W.2 ∘ edge) e ↔ P.Thin T (reported x ∘ edge) e := by
      refine forall_congr' fun i => forall_congr' fun u => forall_congr' fun h => ?_
      have hi : i ∈ K.sites := by
        obtain ⟨a,b⟩ := K.sites_of_mem he
        rcases h with l|l
        · simpa only [l] using a
        simpa only [l] using b
      rw [P.fan_agree T e (N := reported W.2 ∘ edge) (N' := reported x ∘ edge)
        (fun h => view_link same read ok hv hW inside hi h)]
    simp only [freeChoice,eq,thin]
  simp [freeChoice,he]

/-- At every completed center the deterministic partner chosen from
the component's reported word is exactly the partner used for chart
transfers. The statement allows an arbitrary sequence of cuts. -/
theorem wordChoice_view :
    P.wordChoice T (reported W.2 ∘ edge) K = P.thinChoice T G edge M x K := by
  rw [← P.wordChoice_chart T same M read.legal,wordChoice,wordChoice,
    P.freeChoice_view T same read ok hv hW inside]

end TriangleFree.Forest.Model

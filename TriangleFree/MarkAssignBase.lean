-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkPage
public import TriangleFree.ForwardChoice

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f c : Fin m} {K : G.Page} {M N : Word m}
    {pay : G.Page → Fin m}

/-- A visible new chord charges a missing partner. Whenever both
partners are missing, the chosen one is unmarked at the center. -/
structure VisiblePay (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) : Prop where
  valid : ∀ K, P.Sight T M N K → N (P.chordOf T K) = true →
    pay K ∈ P.treeEdges T ∧ pay K ∈ K.val ∧ N (pay K) = false
  unmarked : ∀ {K w u v c e f}, Frame K w u v c e f → P.Sight T M N K →
    e ∈ P.treeEdges T → f ∈ P.treeEdges T → N c = true → pay K = e →
    2 ≤ (P.fan T (tint M N) e w).card → N f = true

/-- Two missing visible partners use both old incidences at their
center. Hence every union spoke there belongs to the new word,
including spokes of leaves which are themselves invisible. -/
theorem Frame.fan_union_eq (H : Frame K w u v c e f)
    (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T)
    (cap : ∀ i, G.degree M i ≤ 2) (oldE : M e = true) (oldF : M f = true) :
    P.fan T (tint M N) e w = P.fan T N e w := by
  obtain ⟨_,hu,hv⟩ := H.inside he hf
  ext L
  constructor
  · intro h
    obtain ⟨hl,x,out,y,i,j,J,active⟩ := mem_fan.mp h
    refine mem_fan.mpr ⟨hl,x,out,y,i,j,J,?_⟩
    rcases Bool.or_eq_true_iff.mp active with old|new
    · exact (G.slim_paint cap w u v x H.E.ne (fun eq => out (eq ▸ hu))
        (fun eq => out (eq ▸ hv)) ((H.H.paint M).trans oldF) ((H.F.paint M).trans oldE)
        ((J.H.symm.paint M).trans old)).elim
    exact new
  intro h
  obtain ⟨hl,x,out,y,i,j,J,active⟩ := mem_fan.mp h
  exact mem_fan.mpr ⟨hl,x,out,y,i,j,J,Bool.or_eq_true_iff.mpr (.inr active)⟩

end TriangleFree.Forest.Model

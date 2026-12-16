-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCenterFull
public import TriangleFree.MarkCenterBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f c : Fin m} {K L : G.Page} {M N : Word m}

theorem HubPlan.mark_center (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : ∀ i, G.degree M i ≤ 2) (hn : ∀ i, G.degree N i ≤ 2)
    (H : Frame K w u v c e f) (_hk : K ∈ P.T) (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T)
    (vis : ∀ i ∈ K.val, tint M N i = true) (mark : 2 ≤ (P.fan T (tint M N) e w).card) :
    P.MarkCenter T M N K w e f := by
  obtain ⟨left,right,full⟩ := R.mark_full l ev hm hn H he hf vis mark
  have clear : P.fan T (tint M N) f w = ∅ := by
    apply eq_empty_of_forall_notMem
    intro I hI
    obtain ⟨_,x,_,_,_,_,J,on⟩ := mem_fan.mp hI
    have link : G.Links (spokeId f w I) w x := J.spoke_id.symm ▸ J.H.symm
    have spoke := P.spoke_removed hf hI
    rcases full _ x link spoke.2.1 with h|h|⟨L,hL,h⟩
    · exact spoke.2.2 (h.symm ▸ he)
    · exact spoke.2.2 (h.symm ▸ hf)
    exact H.E.ne ((H.H.right_eq ((R.spoke_inj l ev hf he hI hL h).1.symm ▸ H.F)))
  have unique (i x) (hi : G.Links i w x) (on : tint M N i = true) :
      i = e ∨ i = f ∨ x ∉ T := by
    rcases full i x hi on with h|h|⟨L,hL,rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    obtain ⟨_,y,out,_,_,_,J,_⟩ := mem_fan.mp hL
    rw [J.spoke_id] at hi
    exact .inr (.inr ((J.H.symm.right_eq hi) ▸ out))
  have base := fun (L : G.Page) (hl : L ∈ P.T) => H.mark_pages unique hl
  refine ⟨left,right,clear,?_,base,?_⟩
  · intro L hl edge see
    rcases H.flip.mark_pages (fun i x hi on => or_left_comm.mp (unique i x hi on))
        hl edge see with eq|hit
    · exact eq
    rw [clear] at hit
    exact (notMem_empty _ hit).elim
  intro L hl edge see
  exact (base L (mem_chords.mp hl).1 edge see).resolve_right
    (disjoint_left.mp (P.chords_disjoint_fan T (tint M N) e w) hl)

end TriangleFree.Forest.Model

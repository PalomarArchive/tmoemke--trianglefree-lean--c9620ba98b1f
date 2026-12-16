-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookReplacement

@[expose] public section

/-! Every selected chord of an optimum has one selected tree partner. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K : G.Page}
    {x : Word m × β}

theorem HubPlan.chord_shared (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (hf : f ∈ P.treeEdges T)
    (hg : g ∈ P.treeEdges T) : P.Shared f ∨ P.Shared g := by
  obtain ⟨_,i,hi,old⟩ := R.bundle l ev hk H.swap.mem hf
  have shared := R.core.all i old
  simp only [H.eq,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · have ch : P.ChordAt T K i := ⟨w,u,v,f,g,H,hf,hg⟩
    obtain ⟨_,hu,hv⟩ := H.inside hf hg
    exact (ch.not_tree l (edge_inside H.E (P.strong_eligible (shared.strong l)) hu hv)).elim
  · exact .inl shared
  · exact .inr shared

theorem HubPlan.chord_negative (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (hf : f ∈ P.treeEdges T)
    (hg : g ∈ P.treeEdges T) : P.q e < 0 := by
  rcases R.chord_shared l ev H hk hf hg with sh | sh
  · exact H.swap.flip.third_negative l.exchange ev l.pages hk (sh.strong l)
      ((mem_treeEdges.mp hg).1.2 K hk H.turn.mem)
  · exact H.turn.flip.third_negative l.exchange ev l.pages hk (sh.strong l)
      ((mem_treeEdges.mp hf).1.2 K hk H.swap.mem)

theorem HubPlan.chord_partner (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (hf : f ∈ P.treeEdges T)
    (hg : g ∈ P.treeEdges T) (sel : x.1 e = true) :
    (x.1 f = true ∧ x.1 g = false) ∨ (x.1 f = false ∧ x.1 g = true) := by
  cases sf : x.1 f <;> cases sg : x.1 g
  · have bad := (R.chord_negative l ev H hk hf hg).trans (l.pages K hk)
    rcases R.chord_shared l ev H hk hf hg with sh | sh
    · exact (bad.not_ge (H.swap.single_price l.exchange ev l.pages hk
        (sh.strong l) hx px sf sel sg)).elim
    · exact (bad.not_ge (H.turn.single_price l.exchange ev l.pages hk
        (sh.strong l) hx px sg sel sf)).elim
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact (hx.1 K hk (by simp [H.eq,sel,sf,sg])).elim

theorem HubPlan.routed_missing (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (off : x.1 e = false) (hk : K ∈ P.routed T x.1 e) :
    ∀ i ∈ K.val, x.1 i = false → i = e := by
  obtain ⟨ch,ek⟩ := mem_routed.mp hk
  obtain ⟨m,w,u,v,c,r,z,H,hr,hz,sel⟩ := mem_chords.mp ch
  have pat := R.chord_partner l ev hx px H m hr hz sel
  have unique : ∃ t, ∀ i ∈ K.val, x.1 i = false → i = t := by
    rcases pat with ⟨sr,_⟩|⟨_,sz⟩
    · exact ⟨z,by simp [H.eq,sel,sr]⟩
    · exact ⟨r,by simp [H.eq,sel,sz]⟩
  obtain ⟨_,uniq⟩ := unique
  exact fun i hi miss => (uniq i hi miss).trans (uniq e ek off).symm

theorem HubPlan.routed_complete (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (_he : e ∈ P.treeEdges T) (off : x.1 e = false) (link : G.Links e u v)
    (hk : K ∈ P.routed T x.1 e) :
    ∃ w f g, Frame K w u v e f g ∧ x.1 f = true ∧ x.1 g = true := by
  obtain ⟨w,g,f,hg,hf,eq⟩ := link.spokes K (mem_routed.mp hk).2
  have H : Frame K w u v e f g := ⟨link,hf.symm,hg.symm,by rw [eq,pair_comm g f]⟩
  have uniq := R.routed_missing l ev hx px off hk
  refine ⟨w,f,g,H,?_,?_⟩
  · cases h : x.1 f
    · exact (hf.apart link.symm hg.ne.symm (uniq f H.swap.mem h)).elim
    · rfl
  · cases h : x.1 g
    · exact (hg.apart link hf.ne.symm (uniq g H.turn.mem h)).elim
    · rfl

theorem HubPlan.routed_charge (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (_he : e ∈ P.treeEdges T) (off : x.1 e = false) {pay : G.Page → Fin m}
    (assign : P.Allocates T x.1 pay) :
    P.charged T x.1 pay e = P.routed T x.1 e := by
  ext K
  constructor
  · intro hk
    obtain ⟨ch,eq⟩ := mem_charged.mp hk
    exact mem_routed.mpr ⟨ch,eq ▸ (assign K ch).2.1⟩
  · intro hk
    have ch := (mem_routed.mp hk).1
    obtain ⟨_,mem,miss,_⟩ := assign K ch
    exact mem_charged.mpr ⟨ch,R.routed_missing l ev hx px off hk _ mem miss⟩

end TriangleFree.Forest.Model

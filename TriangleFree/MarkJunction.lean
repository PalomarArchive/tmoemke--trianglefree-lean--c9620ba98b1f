-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkHook
public import TriangleFree.MarkCenterSight

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

/-- A partner may be used at a center when the only visible centered
page there is K and leaf protection at this partner is unnecessary. -/
def Junction (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (K : G.Page) (w : Fin n) (e : Fin m) : Prop :=
  e ∈ P.treeEdges T ∧ e ∈ K.val ∧ AtSite G e w ∧
    (∀ L, P.Sight T M N L → e ∈ L.val → L = K) ∧
    (∀ L, P.Leaf T M N e L → P.Busy T M N pay e)

def CenterPair (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (w : Fin n) (e f : Fin m) : Prop :=
  Opposite M N e f ∧ ∃ K, P.Sight T M N K ∧ ¬ AtSite G (P.chordOf T K) w ∧
    P.Junction T M N pay K w e ∧ P.Junction T M N pay K w f

theorem CenterPair.reverse (h : P.CenterPair T M N pay w e f) :
    P.CenterPair T M N pay w f e := by
  obtain ⟨o,K,s,miss,h,k⟩ := h
  exact ⟨o.symm,K,s,miss,k,h⟩

theorem CenterPair.unique (h : P.CenterPair T M N pay w e f)
    (k : P.CenterPair T M N pay w e g) : f = g := by
  obtain ⟨o,K,_,_,a,b⟩ := h
  obtain ⟨p,L,s,_,c,d⟩ := k
  obtain rfl := a.2.2.2.1 L s c.2.1
  exact page_mate a.2.1 b.2.1 d.2.1 a.2.2.1 b.2.2.1 d.2.2.1 o.ne p.ne

theorem CenterPair.no_chord (l : P.Laws) (h : P.CenterPair T M N pay w e f)
    (k : P.ChordPair T M N pay w e c) : False := by
  obtain ⟨_,K,_,miss,a,_⟩ := h
  rcases k with k|k
  · obtain ⟨_,_,_,_,hit,_,L,s,mem,rfl⟩ := k.data l
    obtain rfl := a.2.2.2.1 L s mem
    exact miss hit
  exact (k.data l).2.2.1 a.1

/-- Only use a marked pair on the side that has a charge to
protect. Saturation at the center frees its other partner. -/
theorem HubPlan.close_mark (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : G.Feasible M) (hn : G.Feasible N) (H : Frame K w u v c e f)
    (hf : f ∈ P.treeEdges T) (need : P.Needs T M N pay e K)
    (mark : 2 ≤ (P.fan T (tint M N) e w).card) (op : Opposite M N e f) :
    P.CenterPair T M N pay w e f := by
  have s := need.1
  have he := need.2.1
  have sat := R.mark_center l ev hm.1 hn.1 H s.page he hf s.2 mark
  refine ⟨op,K,s,?_,⟨he,H.swap.mem,at_link H.F,fun _ => sat.base_sight,
    fun _ _ => ⟨K,need⟩⟩,hf,H.turn.mem,at_link H.H,fun _ => sat.other_sight,
    fun _ leaf => (sat.no_leaf s leaf).elim⟩
  rw [chord_frame l H he hf s]
  exact fun hit => (site_ends H.E hit).elim H.H.ne H.F.ne

end TriangleFree.Forest.Model

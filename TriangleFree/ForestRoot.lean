-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestOrder

@[expose] public section

/-! A canonical orientation with one root vertex or one central edge per
component. All strong positive-rebate edges are central. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v a b : Fin n} {e : Fin m}

inductive Ascend (P : Model G β) : Fin n → Fin n → Prop
  | stop (i : Fin n) : Ascend P i i
  | step {i j k : Fin n} : P.Parent i j → Ascend P j k → Ascend P i k

def Center (P : Model G β) (a b : Fin n) : Prop :=
  (a = b ∧ ∀ j, ¬ P.Mark j a) ∨ (P.Mark a b ∧ P.Mark b a)

theorem Center.symm (h : P.Center a b) : P.Center b a := by
  rcases h with ⟨rfl,s⟩ | ⟨u,v⟩
  · exact .inl ⟨rfl,s⟩
  · exact .inr ⟨v,u⟩

theorem Laws.parent_or_up (l : P.Laws) (h : P.Adj i j)
    (u : P.Ascend i a) (c : P.Center a b) :
    P.Ascend j a ∨ P.Ascend j b := by
  by_cases hm : P.Mark j i
  · cases u with
    | stop =>
      rcases c with ⟨_,s⟩ | ⟨_,g⟩
      · exact (s j hm).elim
      · exact .inr (l.unique hm g ▸ Ascend.stop j)
    | step p u =>
      rw [l.unique hm p.1]
      exact .inl u
  · have g := (l.marked h).resolve_right hm
    exact .inl (.step ⟨g,hm⟩ u)

theorem Laws.transfer (l : P.Laws) (h : P.Adj i j) (c : P.Center a b)
    (u : P.Ascend i a ∨ P.Ascend i b) : P.Ascend j a ∨ P.Ascend j b :=
  u.elim (fun t => l.parent_or_up h t c) (fun t => (l.parent_or_up h t c.symm).symm)

theorem Laws.connected (l : P.Laws) (h : Relation.EqvGen P.Adj i j) (c : P.Center a b) :
    (P.Ascend i a ∨ P.Ascend i b) ↔ (P.Ascend j a ∨ P.Ascend j b) := by
  induction h with
  | rel _ _ h => exact ⟨l.transfer h c,l.transfer h.symm c⟩
  | refl _ => exact Iff.rfl
  | trans _ _ _ _ _ u v => exact u.trans v
  | symm _ _ _ u => exact u.symm

theorem Laws.root (l : P.Laws) (v : Fin n) :
    ∃ a b, Relation.EqvGen P.Adj v a ∧ P.Center a b ∧
      ∀ i, Relation.EqvGen P.Adj v i → P.Ascend i a ∨ P.Ascend i b := by
  classical
  let S := Finset.univ.filter (Relation.EqvGen P.Adj v)
  have mem (i : Fin n) : i ∈ S ↔ Relation.EqvGen P.Adj v i := by simp [S]
  obtain ⟨a,ha,least⟩ := S.exists_min_image P.z ⟨v,(mem v).mpr (.refl v)⟩
  have hva := (mem a).mp ha
  have source : ∃ b, P.Center a b := by
    by_cases h : ∃ b, P.Mark b a
    · obtain ⟨b,hb⟩ := h
      refine ⟨b,.inr ⟨?_,hb⟩⟩
      by_contra hn
      have hvb := Relation.EqvGen.trans _ _ _ hva (.rel _ _ hb.1.symm)
      exact (least b ((mem b).mpr hvb)).not_gt (l.increase ⟨hb,hn⟩)
    · exact ⟨a,.inl ⟨rfl,fun j g => h ⟨j,g⟩⟩⟩
  obtain ⟨b,hb⟩ := source
  refine ⟨a,b,hva,hb,fun i hi => ?_⟩
  exact (l.connected (.trans _ _ _ (.symm _ _ hva) hi) hb).mp (.inl (.stop _))

theorem Laws.double_end (l : P.Laws) (u : P.Ascend i a) (c : P.Center a b)
    (h : P.Mark i j) (g : P.Mark j i) : i = a ∧ j = b := by
  cases u with
  | stop =>
    rcases c with ⟨_,s⟩ | ⟨_,r⟩
    · exact (s j g).elim
    · exact ⟨rfl,l.unique g r⟩
  | step p _ =>
    have hh := l.unique p.1 g
    exact (p.2 (hh.symm ▸ h)).elim

theorem Laws.compass (l : P.Laws) (h : P.Adj i j) (u : P.Ascend i a ∨ P.Ascend i b)
    (c : P.Center a b) :
    P.Parent j i ∨ P.Parent i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  by_cases f : P.Mark i j
  · by_cases g : P.Mark j i
    · exact .inr (.inr (u.imp (fun t => l.double_end t c f g)
        (fun t => l.double_end t c.symm f g)))
    · exact .inl ⟨f,g⟩
  · exact .inr (.inl ⟨(l.marked h).resolve_left f,f⟩)

theorem rebate_symm (P : Model G β) (i j : Fin n) : P.rebate i j = P.rebate j i := by
  simp only [rebate, add_comm (P.z i), Finset.pair_comm i j]

theorem Laws.central (l : P.Laws) (h : G.Links e i j) (hs : P.Strong e)
    (r : 0 < P.rebate i j) (u : P.Ascend i a ∨ P.Ascend i b) (c : P.Center a b) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  rcases l.compass ⟨e,h,P.strong_eligible hs⟩ u c with f | g | done
  · exact (r.ne' ((l.prices f h).2.2.2.2 hs)).elim
  · rw [P.rebate_symm] at r
    exact (r.ne' ((l.prices g h.symm).2.2.2.2 hs)).elim
  · exact done

theorem Laws.unique_rebate (l : P.Laws) {f : Fin m} {t : Fin n}
    (h : G.Links e i j) (g : G.Links f k t) (he : P.Strong e) (hf : P.Strong f)
    (u : Relation.EqvGen P.Adj i k) (ri : 0 < P.rebate i j) (rk : 0 < P.rebate k t) :
    e = f := by
  obtain ⟨a,b,_,c,reach⟩ := l.root i
  have he' : G.Links e a b := by
    rcases l.central h he ri (reach _ (.refl _)) c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  have hf' : G.Links f a b := by
    rcases l.central g hf rk (reach _ u) c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact g
    · exact g.symm
  exact he'.unique hf'

/-- The selected graph and the witnesses from the original objective are
fixed before any direction is queried. -/
theorem graph_forest {M : Word m} {w : Vec m} (hw : Best G.family w M)
    (hc : G.Covered M w) :
    ∃ T : Finset G.Page, let R := Model.mk (vacuous n) T w
    R.opt 0 = value w M ∧ R.Indispensable ∧ R.Slack ∧
    (∀ X ∈ ties G.family M w, R.Valid 0 (X,()) ∧ R.pay (X,()) = R.opt 0) ∧
    (R.Exchange → R.Laws ∧ Acyclic R.Adj ∧ ∀ i, ∃ a b, Relation.EqvGen R.Adj i a ∧
      R.Center a b ∧ ∀ j, Relation.EqvGen R.Adj i j → R.Ascend j a ∨ R.Ascend j b) := by
  obtain ⟨T,eq,hi,hx⟩ := minimize_graph hw
  have hs := slack_of_covered hc hx
  refine ⟨T,eq,hi,hs,hx,fun ex => ?_⟩
  have l : (Model.mk (vacuous n) T w).Laws := ⟨ex,hs,hi⟩
  exact ⟨l,l.forest,l.root⟩

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}
    {F : Fin m → Fin n → Fin m → Fin m → Prop}

theorem HubPlan.fans (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : G.Feasible M) (hn : G.Feasible N) : ∃ F, P.FansOK T M N F := by
  have every (e : Fin m) : ∃ J, e ∈ P.treeEdges T → P.LeafPairs T M N e J := by
    by_cases he : e ∈ P.treeEdges T
    · obtain ⟨J,p⟩ := R.leaf_pairs l ev hm.1 hn.1
        (fun K _ => ((G.feasible_iff_avoids _).mp hm).2 K (mem_univ _))
        (fun K _ => ((G.feasible_iff_avoids _).mp hn).2 K (mem_univ _)) he
      exact ⟨J,fun _ => p⟩
    exact ⟨fun _ _ _ => False,fun h => (he h).elim⟩
  choose F h using every
  exact ⟨F,h⟩

namespace FansOK
variable (fans : P.FansOK T M N F) (l : P.Laws)
include fans l

theorem data (h : P.bookPair T M N pay F v i j) :
    AtSite G i v ∧ Opposite M N i j ∧ i ∈ P.removed T := by
  rcases h with h|h|h
  · obtain ⟨hit,op,_,he,_,_,leaf,hi⟩ := fans.info h
    exact ⟨hit,op,leaf.gone he hi⟩
  · rcases h with h|h
    · obtain ⟨_,_,_,hit,_,op,_,s,hi,_⟩ := h.data l
      exact ⟨hit,op,s.gone l hi⟩
    obtain ⟨_,_,_,_,hit,op,_,s,_,rfl⟩ := h.data l
    exact ⟨hit,op.symm,s.gone l (s.ch l).mem⟩
  obtain ⟨op,_,s,_,base,_⟩ := h
  exact ⟨base.2.2.1,op,s.gone l base.2.1⟩

theorem disjoint (R : P.HubPlan S T a b d own) (ev : P.EvenExchange)
    (v : Fin n) : Prescription (P.bookPair T M N pay F v) := by
  constructor
  · rintro _ _ (h|h|h)
    · exact .inl (fans.reverse h)
    · exact .inr (.inl h.symm)
    exact .inr (.inr h.reverse)
  · exact fun h => (fans.data l h).2.1.ne
  rintro i j t (h|h|h) (k|k|k)
  · exact fans.unique R l ev h k
  · exact (fans.no_chord l h k).elim
  · exact (fans.no_center h k).elim
  · exact (fans.no_chord l k h).elim
  · exact chord_pair_unique l h k
  · exact (k.no_chord l h).elim
  · exact (fans.no_center k h).elim
  · exact (h.no_chord l k).elim
  exact h.unique k

theorem turns (R : P.HubPlan S T a b d own) (ev : P.EvenExchange)
    (hm : G.Feasible M) (hn : G.Feasible N) :
    P.BookTurns T M N pay (P.bookPair T M N pay F) := by
  constructor
  · exact fun _ _ _ h => (fans.data l h).2.1
  · intro e he free K hk
    obtain ⟨v,i,j,h,hi,hj⟩ := (fans e he).2.2 K hk
    exact ⟨v,i,j,.inl ⟨e,he,free,h⟩,hi,hj⟩
  · intro e K want
    obtain ⟨L,sel⟩ := want.chosen
    obtain ⟨v,h⟩ := hook_exists l sel
    exact ⟨L,target_wants sel,v,.inr (.inl (.inl h))⟩
  intro K w u v c e f H hf need mark op
  exact .inr (.inr (R.close_mark l ev hm hn H hf need mark op))

end FansOK

/-- All book prescriptions at one step are compatible, for arbitrary
partner choices. Thin allocation is needed only for the payment. -/
theorem HubPlan.book_turns (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hm : G.Feasible M) (hn : G.Feasible N) (pay : G.Page → Fin m) :
    ∃ J, P.BookTurns T M N pay J ∧ (∀ v, Prescription (J v)) ∧
      ∀ v i j, J v i j → AtSite G i v ∧ i ∈ P.removed T := by
  obtain ⟨F,fans⟩ := R.fans l ev hm hn
  exact ⟨_,fans.turns l R ev hm hn,fans.disjoint l R ev,
    fun _ _ _ h => ⟨(fans.data l h).1,(fans.data l h).2.2⟩⟩

end TriangleFree.Forest.Model

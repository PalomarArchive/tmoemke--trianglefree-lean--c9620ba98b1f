-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkMate
public import TriangleFree.TurnRetainBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

/-- A hook joins one tree edge to its chosen changing chord, at
their outer common endpoint. -/
def Hook (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (v : Fin n) (e c : Fin m) : Prop :=
  ∃ K, P.target T M N pay e = some K ∧ c = P.chordOf T K ∧ AtSite G e v ∧ AtSite G c v

def ChordPair (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (v : Fin n) (i j : Fin m) : Prop :=
  P.Hook T M N pay v i j ∨ P.Hook T M N pay v j i

theorem hook_exists (l : P.Laws) (sel : P.target T M N pay e = some K) :
    ∃ v, P.Hook T M N pay v e (P.chordOf T K) := by
  have req := (target_wants sel).1
  obtain ⟨v,left,right⟩ := TurnRule.page_meet req.2.2.1 (req.1.ch l).mem
  exact ⟨v,K,sel,rfl,left,right⟩

theorem Hook.data (l : P.Laws) (h : P.Hook T M N pay v e c) :
    P.Busy T M N pay e ∧ e ∈ P.treeEdges T ∧ c ∉ P.treeEdges T ∧
    AtSite G e v ∧ AtSite G c v ∧ Opposite M N e c ∧
    ∃ K, P.Sight T M N K ∧ e ∈ K.val ∧ c = P.chordOf T K := by
  obtain ⟨K,sel,rfl,he,hc⟩ := h
  have a := target_wants sel
  exact ⟨⟨K,a.1⟩,a.1.2.1,(a.1.1.ch l).not_tree l,he,hc,a.opp,K,a.1.1,a.1.2.2.1,rfl⟩

theorem chord_pair_unique (l : P.Laws) (h : P.ChordPair T M N pay v i j)
    (k : P.ChordPair T M N pay v i t) : j = t := by
  rcases h with h|h <;> rcases k with k|k
  · obtain ⟨A,a,rfl,_⟩ := h
    obtain ⟨B,b,rfl,_⟩ := k
    rw [Option.some.inj (a.symm.trans b)]
  · exact ((k.data l).2.2.1 (h.data l).2.1).elim
  · exact ((h.data l).2.2.1 (k.data l).2.1).elim
  obtain ⟨_,_,_,hj,hi,x,A,a,ja,eq⟩ := h.data l
  obtain ⟨_,_,_,ht,_,y,B,b,tb,eq'⟩ := k.data l
  have same := P.chord_inj l a.1 b.1 (eq.symm.trans eq')
  subst B
  exact page_mate (eq.symm ▸ (a.ch l).mem) ja tb hi hj ht x.ne.symm y.ne.symm

end TriangleFree.Forest.Model

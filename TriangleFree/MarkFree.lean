-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkJunction
public import TriangleFree.MarkLeafSep

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

variable {F : Fin m → Fin n → Fin m → Fin m → Prop}

def FansOK (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (F : Fin m → Fin n → Fin m → Fin m → Prop) :=
  ∀ e ∈ P.treeEdges T, P.LeafPairs T M N e (F e)

def FreePair (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (pay : G.Page → Fin m)
    (F : Fin m → Fin n → Fin m → Fin m → Prop) (v : Fin n) (i j : Fin m) : Prop :=
  ∃ e ∈ P.treeEdges T, ¬ P.Busy T M N pay e ∧ F e v i j

variable (fans : P.FansOK T M N F)
include fans

theorem FansOK.reverse (h : P.FreePair T M N pay F v i j) :
    P.FreePair T M N pay F v j i := by
  obtain ⟨e,he,b,p⟩ := h
  exact ⟨e,he,b,((fans e he).1 v).swap p⟩

theorem FansOK.info (h : P.FreePair T M N pay F v i j) :
    AtSite G i v ∧ Opposite M N i j ∧
    ∃ e ∈ P.treeEdges T, ¬ P.Busy T M N pay e ∧
      ∃ K, P.Leaf T M N e K ∧ i ∈ K.val := by
  obtain ⟨e,he,b,p⟩ := h
  obtain ⟨K,hk,ki,_,hit,ne,x⟩ := (fans e he).2.1 _ _ _ p
  obtain ⟨_,_,_,_,_,_,y⟩ := (fans e he).2.1 _ _ _ (((fans e he).1 v).swap p)
  exact ⟨hit,⟨ne,x,y.symm⟩,e,he,b,K,hk,ki⟩

theorem FansOK.unique (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (h : P.FreePair T M N pay F v i j) (k : P.FreePair T M N pay F v i t) : j = t := by
  obtain ⟨e,he,_,p⟩ := h
  obtain ⟨f,hf,_,q⟩ := k
  obtain ⟨K,hk,ki,_⟩ := (fans e he).2.1 _ _ _ p
  obtain ⟨L,hl,li,_⟩ := (fans f hf).2.1 _ _ _ q
  obtain rfl := R.leaf_meet l ev he hf hk hl ki li
  exact ((fans e he).1 v).unique p q

theorem FansOK.no_chord (l : P.Laws) (h : P.FreePair T M N pay F v i j)
    (k : P.ChordPair T M N pay v i t) : False := by
  obtain ⟨_,_,e,he,b,K,hk,ki⟩ := fans.info h
  rcases k with k|k
  · have a := k.data l
    obtain rfl := hk.only_tree a.2.1 ki
    exact b a.1
  obtain ⟨_,_,_,_,_,_,_,hs,_,rfl⟩ := k.data l
  exact hk.not_chord l he hs ki

theorem FansOK.no_center (h : P.FreePair T M N pay F v i j)
    (k : P.CenterPair T M N pay v i t) : False := by
  obtain ⟨_,_,e,_,b,K,hk,ki⟩ := fans.info h
  obtain ⟨_,_,_,_,a,_⟩ := k
  obtain rfl := hk.only_tree a.1 ki
  exact b (a.2.2.2.2 K hk)

end TriangleFree.Forest.Model

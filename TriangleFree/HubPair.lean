-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubPlan
public import TriangleFree.AssignBound

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}

/-- No tree edge or chord of a centered prescribed page remains. -/
def Exterior (P : Model G β) (T : Finset (Fin n)) (x : Word m × β) : Prop :=
  (∀ e ∈ P.treeEdges T, x.1 e = false) ∧
  ∀ (u v w : Fin n), u ∈ T → v ∈ T → w ∈ T → ∀ e f g K,
    Frame K w u v e f g → K ∈ P.T → P.Eligible f → P.Eligible g → x.1 e = false

def LeafHit (P : Model G β) (T : Finset (Fin n)) (x : Word m × β)
    (i j : Fin n) (K : G.Page) : Prop :=
  K ∈ P.T ∧ ∃ w ∉ T, ∃ e f g, Frame K w i j e f g ∧ e ∈ P.treeEdges T ∧
    x.1 f = true ∧ x.1 g = true

theorem Exterior.cases (ext : P.Exterior T x) (tree : P.Tree T) (l : P.Laws)
    (hi : i ∈ T) (hj : j ∈ T) (hx : P.Valid (holes T i j) x) :
    P.GoodPair x i j ∨ ∃ e K, G.Links e i j ∧ P.Eligible e ∧ x.1 e = false ∧ P.Hit x e K := by
  by_cases hit : ∃ e K, G.Links e i j ∧ P.Eligible e ∧ x.1 e = false ∧ P.Hit x e K
  · exact .inr hit
  left
  constructor
  · intro e h good
    have m := ext.1 e (edge_inside h good hi hj)
    refine ⟨m,fun K hk sel => ?_⟩
    obtain ⟨_,_,_,_,_,eq,_⟩ := h.at_put K (hx.1 K hk) sel
    exact hit ⟨e,K,h,good,m,hk,by simp [eq],sel⟩
  · intro w iw wj e f g he hf hg K hk eq
    obtain ⟨_,sub,_,_,_,r⟩ := tree i hi j hj
    have hw := sub (r.middle l hg.ne iw wj)
    obtain ⟨_,he',ge⟩ := iw
    obtain ⟨_,hf',gf⟩ := wj
    obtain rfl := he.unique he'
    obtain rfl := hf.unique hf'
    exact ext.2 i j w hi hj hw g f e K
      ⟨hg,hf,he.symm,by rw [eq]; ext t; simp; tauto⟩ hk gf ge

theorem Exterior.leaf (ext : P.Exterior T x) (tree : P.Tree T) (l : P.Laws)
    (hi : i ∈ T) (hj : j ∈ T) (hx : P.Valid (holes T i j) x)
    (h : G.Links e i j) (good : P.Eligible e) (hit : P.Hit x e K) : P.LeafHit T x i j K := by
  obtain ⟨w,f,g,hf,hg,eq,sf,sg⟩ := h.at_put K (hx.1 K hit.1) hit.2.2
  refine ⟨hit.1,w,?_,e,g,f,⟨h,hg.symm,hf.symm,by rw [eq,pair_comm]⟩,
    edge_inside h good hi hj,sg,sf⟩
  intro hw
  have far := l.leaf_outside h hf hg hit.1 (by simp [eq]) (by simp [eq]) good
    (fun gf => by rw [ext.1 f (edge_inside hf gf hi hw)] at sf; contradiction)
    (fun gg => by rw [ext.1 g (edge_inside hg gg hj hw)] at sg; contradiction)
  exact far (tree.connected hi hw)

noncomputable def allowance (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b i j : Fin n) (V : Finset (Fin n)) : ℚ :=
  P.opt (del T) + (P.assigned T own i + P.assigned T own j -
    ∑ e ∈ P.treeEdges V, P.budget a b e) / 2

theorem HubPlan.pair (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route i j V W B L') (sub : V ⊆ T) (hx : P.Valid (holes T i j) x)
    (ext : P.Exterior T x) :
    P.pay x ≤ P.allowance T own a b i j V ∨
      ∃ K, P.LeafHit T x i j K ∧ P.pay x ≤ P.allowance T own a b i j V + P.pagePrice a b K := by
  have ha := R.sub R.first
  have hb := R.sub R.second
  have sum : (∑ e ∈ P.treeEdges V, P.budget a b e) =
      ∑ e ∈ P.treeEdges V, P.adjustedLength (P.assigned T own) e := by
    refine sum_congr rfl fun e he => (R.owner.length l ev R.ab ha hb ?_).symm
    obtain ⟨g,hi,hj⟩ := mem_treeEdges.mp he
    exact mem_treeEdges.mpr ⟨g,sub hi,sub hj⟩
  have hi := sub r.first
  have hj := sub r.last
  unfold allowance
  rw [sum,r.adjusted_distance l]
  rcases ext.cases R.tree l hi hj hx with g|⟨e,K,h,good,m,hit⟩
  · exact .inl (R.owner.safe l ev R.edge R.strong ha hb R.tree r sub hx g)
  · exact .inr ⟨K,ext.leaf R.tree l hi hj hx h good hit,
      R.owner.hit l ev R.edge R.strong ha hb R.tree r sub hx h good m hit⟩

end TriangleFree.Forest.Model

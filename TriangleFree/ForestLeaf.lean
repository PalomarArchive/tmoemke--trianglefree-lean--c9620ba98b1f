-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestChord

@[expose] public section

/-! A leaf page on an eligible edge has its tip outside the entire
eligible component, provided neither spoke is eligible. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {u v x a b : Fin n} {e f g : Fin m} {K : G.Page}

theorem Laws.no_triangle (l : P.Laws) (h : P.Adj u v) (p : P.Adj u x) (q : P.Adj v x) :
    False := by
  obtain ⟨j,hj,hj'⟩ := l.forest {u,v,x} ⟨u,by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact q.ne (hj' _ (by simp) _ (by simp) h.symm p.symm)
  · exact p.ne (hj' _ (by simp) _ (by simp) h q.symm)
  · exact h.ne (hj' _ (by simp) _ (by simp) p q)

theorem Laws.no_remote (l : P.Laws) (h : P.Adj u v) (p : P.Near u x) (q : P.Near v x) :
    P.Adj u x ∨ P.Adj v x := by
  rcases p with p | ⟨a,ua,ax⟩
  · exact .inl p
  rcases q with q | ⟨b,vb,bx⟩
  · exact .inr q
  by_contra hon
  have ne : a ≠ b := by
    rintro rfl
    exact l.no_triangle h ua vb
  have h₁ : v ≠ a := by
    rintro rfl
    exact hon (.inr ax)
  have h₂ : u ≠ b := by
    rintro rfl
    exact hon (.inl bx)
  have ux : u ≠ x := by
    rintro rfl
    exact hon (.inr h.symm)
  have vx : v ≠ x := by
    rintro rfl
    exact hon (.inl h)
  obtain ⟨j,hj,hj'⟩ := l.forest {u,v,x,a,b} ⟨u,by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact h₁ (hj' _ (by simp) _ (by simp) h.symm ua.symm)
  · exact h₂ (hj' _ (by simp) _ (by simp) h vb.symm)
  · exact ne (hj' _ (by simp) _ (by simp) ax bx)
  · exact ux (hj' _ (by simp) _ (by simp) ua ax.symm)
  · exact vx (hj' _ (by simp) _ (by simp) vb bx.symm)

theorem Laws.leaf_outside (l : P.Laws) (h : G.Links e u v) (p : G.Links f u x)
    (q : G.Links g v x) (hk : K ∈ P.T) (hf : f ∈ K.val) (hg : g ∈ K.val)
    (ht : P.Eligible e) (nf : ¬ P.Eligible f) (ng : ¬ P.Eligible g) :
    ¬Relation.EqvGen P.Adj u x := by
  intro conn
  have uv : P.Adj u v := ⟨e,h,ht⟩
  have ux := l.near p hk hf conn
  have vx := l.near q hk hg (.trans _ _ _ (.rel _ _ uv.symm) conn)
  rcases l.no_remote uv ux vx with ⟨_,hf',good⟩ | ⟨_,hg',good⟩
  · exact nf (by rwa [p.unique hf'])
  · exact ng (by rwa [q.unique hg'])

end TriangleFree.Forest.Model

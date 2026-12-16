-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyStackBase
public import TriangleFree.OccupyProduct

@[expose] public section

/-! Concatenation preserves the load and score of each factor, including
when both factors use the same vertices. -/
namespace TriangleFree.Forest.Tag
open Graph Finset
variable {n l k : ℕ} {β γ : Type} {O : Occupancy n β} {R : Occupancy n γ}

theorem load_append (f : Fin l → Fin n) (g : Fin k → Fin n) (W : Word (l+k)) :
    load (Fin.append f g) W = load f (first W) + load g (second W) := by
  funext v
  rw [load,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Pi.add_apply,load,first,second,Function.comp_apply]

noncomputable def Encoding.stack (p : Encoding O l) (q : Encoding R k) :
    Encoding (Tag.stack O R) (l+k) where
  loc := Fin.append p.loc q.loc
  S := product p.S q.S
  F := sumScore p.F q.F
  exchange := exchange_product p.exchange q.exchange
  even W hw := by
    obtain ⟨hx,hy⟩ := (mem_product _ _ _).mp hw
    obtain ⟨u,hu⟩ := p.even _ hx
    obtain ⟨v,hv⟩ := q.even _ hy
    refine ⟨u+v,?_⟩
    rw [load_append]
    simp only [Pi.add_apply,sum_add_distrib,hu,hv,Int.cast_add,mul_add]
  read a := by
    obtain ⟨X,hx,lx,bx⟩ := p.read a.1
    obtain ⟨Y,hy,ly,by'⟩ := q.read a.2
    have fst : first (Fin.append X Y) = X := by
      funext i
      exact Fin.append_left _ _ _
    have snd : second (Fin.append X Y) = Y := by
      funext i
      exact Fin.append_right _ _ _
    refine ⟨Fin.append X Y,?_,?_,?_⟩
    · rw [mem_product,fst,snd]
      exact ⟨hx,hy⟩
    · rw [load_append,fst,snd]
      exact congrArg₂ (· + ·) lx ly
    · rw [sumScore,fst,snd]
      exact add_le_add bx by'
  write W hw := by
    obtain ⟨hx,hy⟩ := (mem_product _ _ _).mp hw
    obtain ⟨b,lb,sb⟩ := p.write _ hx
    obtain ⟨c,lc,sc⟩ := q.write _ hy
    refine ⟨(b,c),?_,add_le_add sb sc⟩
    rw [load_append]
    exact congrArg₂ (· + ·) lb lc

end TriangleFree.Forest.Tag

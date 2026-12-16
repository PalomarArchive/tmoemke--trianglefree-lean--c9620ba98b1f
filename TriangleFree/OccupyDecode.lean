-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyMerge
public import TriangleFree.OccupyOrdinary
public import TriangleFree.OccupySlack
public import TriangleFree.OccupyBits

@[expose] public section

/-! Reconstruction for independent choices of flipped groups. The slack
columns give a separate upper bound for each of the two new loads.
Sign agreement at deleted vertices protects individual edge counts. -/
namespace TriangleFree.Forest.Tag
open Finset Graph
variable {n m l : ℕ} {β : Type} {G : Graph n m} {P : Model G β}
  {x y : Word m × β} {r s : Vec n} {X Y : Word l}

theorem Encoding.columns (p : Encoding P.O l)
    (hr : ∀ v, ∃ t : ℕ, r v = t) (hs : ∀ v, ∃ t : ℕ, s v = t)
    (hx : P.Valid r x) (hy : P.Valid s y)
    (hX : X ∈ p.S) (hY : Y ∈ p.S)
    (u : P.O.load x.2 = load p.loc X) (v : P.O.load y.2 = load p.loc Y)
    (px : P.O.score x.2 ≤ p.F X) (py : P.O.score y.2 ≤ p.F Y) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Vec n) (tag : ι → Finset (Fin l)) (c : ι → ℚ),
      Columns r s X Y d tag ∧ Decode P r s x y p.S p.F X Y d tag c := by
  have capX : ∀ j, G.degree x.1 j + load p.loc X j + r j ≤ 2 := u ▸ hx.2
  have capY : ∀ j, G.degree y.1 j + load p.loc Y j + s j ≤ 2 := v ▸ hy.2
  obtain ⟨dx,lx,ux⟩ := caps G x.1 p.loc X hr capX
  obtain ⟨dy,ly,uy⟩ := caps G y.1 p.loc Y hs capY
  obtain ⟨ι,fi,a,c,ta,sa,ea,la,ra,ord⟩ :=
    ordinary G P.T P.w x.1 y.1 r s dx dy hx.1 hy.1 lx ly
  obtain ⟨κ,fk,b,t,cover,sep,tb,sb,eb,lb,rb,occ⟩ := bits p.loc X Y r s ux uy
  obtain ⟨τ,ft,q,total,sq,eq,lq,rq,bound⟩ :=
    slack G x.1 y.1 r s p.loc X Y hr hs (load_natural _ _) (load_natural _ _)
      (p.even X hX) (p.even Y hY) capX capY
  rw [← ta,← tb] at total
  refine ⟨ι ⊕ κ ⊕ τ,inferInstance,_,_,triSum c (fun _ => 0) (fun _ => 0),
    merge_columns a b q t cover sep total sa sb sq ea eb eq la lb lq ra rb rq,?_⟩
  intro D E A C ha hc changes cost deleted _
  obtain ⟨L,R,hl,hr',ld,rd,lp,rp,fresh,preserve⟩ := ord D.toLeft E.toLeft deleted.first
  obtain ⟨da,dc⟩ := occ _ _ A C changes.middle
  obtain ⟨i,hi,pi⟩ := p.write A ha
  obtain ⟨j,hj,pj⟩ := p.write C hc
  refine ⟨(L,i),(R,j),⟨hl,fun w => ?_⟩,⟨hr',fun w => ?_⟩,?_,fresh,preserve⟩
  · dsimp only
    rw [ld,hi,da,tri_total]
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith only [(bound D.toRight.toRight w).1]
  · dsimp only
    rw [rd,hj,dc,tri_total]
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith only [(bound E.toRight.toRight w).2]
  · simp only [tri_total,sum_const_zero,add_zero] at cost
    simp only [Model.pay,lp,rp]
    linarith only [px,py,pi,pj,cost]

end TriangleFree.Forest.Tag

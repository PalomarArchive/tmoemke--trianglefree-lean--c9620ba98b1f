-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldPart

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy.Books
open Graph Finset Wiring BookPath Query
open scoped Classical
variable {n m k l : ℕ} {G : Graph n m} {M : Word m} {D E : Panel n} {H : Graph n k}
    {K : Graph n l} {w : Vec k} {F : Finset (Fin k)} {edge : Fin l → Fin k}
    {page : K.Page → H.Page} {ι : Fin k → Fin m}
    (b : Books D m) (t : Books E m)

def join : Books (D.join E) m where
  read
    | ⟨.inl i,j⟩ => .inl (b.read ⟨i,j⟩)
    | ⟨.inr i,j⟩ => .inr (t.read ⟨i,j⟩)
  move
    | .inl i,.inl j => b.move i j
    | .inr i,.inr j => t.move i j
    | _,_ => 0
  gateSignal x
    | ⟨.inl i,j⟩ => b.gateSignal x ⟨i,j⟩
    | ⟨.inr i,j⟩ => t.gateSignal x ⟨i,j⟩
  starSignal x
    | ⟨.inl i,j⟩ => b.starSignal x ⟨i,j⟩
    | ⟨.inr i,j⟩ => t.starSignal x ⟨i,j⟩

variable (C : H.Cut F K edge page)
    (L : D.Layout H (fun e => if e ∈ F then w e else 0)) (P : E.Layout K (w ∘ edge))

theorem fee_left (i : D.I) (x : Transcript n m) :
    (b.join t).fee M (L.prepend C P) ι (.inl i) x = b.fee M L ι i x := by
  unfold fee
  change _ + (∑ j : D.I ⊕ E.I, (b.join t).move (.inl i) j x) = _
  rw [Fintype.sum_sum_type]
  change _ + ((∑ j, b.move i j x) + ∑ _ : E.I, (0 : ℚ)) = _
  rw [sum_const_zero,add_zero]
  rfl

theorem fee_right (i : E.I) (x : Transcript n m) :
    (b.join t).fee M (L.prepend C P) ι (.inr i) x = t.fee M P (ι ∘ edge) i x := by
  unfold fee
  change _ + (∑ j : D.I ⊕ E.I, (b.join t).move (.inr i) j x) = _
  rw [Fintype.sum_sum_type]
  change _ + ((∑ _ : D.I, (0 : ℚ)) + ∑ j, t.move i j x) = _
  rw [sum_const_zero,zero_add]
  congr 1
  let f (e : Fin k) := Function.extend edge (P.coeff i) (fun _ => 0) e *
    (bit (reported x (ι e)) - bit (M (ι e)))
  change (∑ e, f e) = _
  rw [← sum_subset (subset_univ (univ.image edge)) (f := f) (by
    intro e _ out
    have miss : ¬∃ j, edge j = e := by simpa using out
    simp only [f,Function.extend_apply' _ _ _ miss,zero_mul]),sum_image C.inj.injOn]
  simp only [f,C.inj.extend_apply,Function.comp_apply]

variable {b t L P} {Z : D.State} {Y : E.State}

theorem Gate.left (t : Books E m) (P : E.Layout K (w ∘ edge)) (Y : E.State)
    {i : D.I} (g : b.Gate G M L ι Z i) :
    (b.join t).Gate G M (L.prepend C P) ι (D.pair E Z Y) (.inl i) := by
  cases g with
  | tree reads works =>
    refine .tree (fun j => congrArg Sum.inl (reads j)) ?_
    intro x z c ok
    rw [fee_left]
    exact works x z c ok
  | affine p a changes score seen pays flow =>
    refine .affine p a ?_ score (fun j nz => congrArg Sum.inl (seen j nz)) ?_ ?_
    · intro j k ne hj hk
      exact changes j k ne (fun h eq => hj h (congrArg (D.leftPin E) eq))
        (fun h eq => hk h (congrArg (D.leftPin E) eq))
    · intro x z c ok
      rw [fee_left]
      exact pays x z c ok
    obtain ⟨A,u,v⟩ := flow
    exact ⟨A,u,v⟩

theorem Gate.right (b : Books D m) (L : D.Layout H (fun e => if e ∈ F then w e else 0))
    (Z : D.State) {i : E.I} (g : t.Gate G M P (ι ∘ edge) Y i) :
    (b.join t).Gate G M (L.prepend C P) ι (D.pair E Z Y) (.inr i) := by
  cases g with
  | tree reads works =>
    refine .tree (fun j => congrArg Sum.inr (reads j)) ?_
    intro x z c ok
    rw [fee_right]
    exact works x z c ok
  | affine p a changes score seen pays flow =>
    refine .affine p a ?_ score (fun j nz => congrArg Sum.inr (seen j nz)) ?_ ?_
    · intro j k ne hj hk
      exact changes j k ne (fun h eq => hj h (congrArg (D.rightPin E) eq))
        (fun h eq => hk h (congrArg (D.rightPin E) eq))
    · intro x z c ok
      rw [fee_right]
      exact pays x z c ok
    obtain ⟨A,u,v⟩ := flow
    exact ⟨A,u,v⟩

end TriangleFree.Forest.Stage.Assembly.Copy.Books

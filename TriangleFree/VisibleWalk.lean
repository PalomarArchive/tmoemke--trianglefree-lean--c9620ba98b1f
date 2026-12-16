-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleBase

@[expose] public section

/-! A finite obstruction to rigidity. A walk records the two incoming
colors and the color from the previous vertex to the next. The degree
equation and the prohibition of a monochromatic triple govern each step.
Two concrete walks certify every boundary pair of the same parity. -/
namespace TriangleFree.Graph.Visible

structure State where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def State.par (s : State) := s.a ^^ s.b ^^ s.c

def legal (s t : State) : Bool :=
  (s.c == t.a) && (s.a.toNat + s.b.toNat + t.b.toNat + t.c.toNat == 2) &&
    (!(s.b == s.c && s.c == t.b))

theorem same_par (s t : State) (h : legal s t) : s.par = t.par := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> rcases t with ⟨_|_,_|_,_|_⟩ <;>
    first | rfl | exact absurd h (by decide)

def st : ℕ → State
  | 0 => ⟨false, false, false⟩
  | 1 => ⟨false, false, true⟩
  | 2 => ⟨false, true, false⟩
  | 3 => ⟨false, true, true⟩
  | 4 => ⟨true, false, false⟩
  | 5 => ⟨true, false, true⟩
  | 6 => ⟨true, true, false⟩
  | _ => ⟨true, true, true⟩

def seqOf (L : List ℕ) (i : ℕ) := st (L[i]?.getD 0)

def Valid (s t : State) (u : ℕ → State) : Prop :=
  u 0 = s ∧ u 10 = t ∧ ∀ i : Fin 10, legal (u i) (u (i.val+1))

instance (s t : State) (u : ℕ → State) : Decidable (Valid s t u) := by
  unfold Valid
  infer_instance

set_option maxHeartbeats 800000 in
theorem alternatives (s t : State) (h : s.par = t.par) :
    ∃ u v, Valid s t u ∧ Valid s t v ∧ ∃ i : Fin 11, u i.val ≠ v i.val := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> rcases t with ⟨_|_,_|_,_|_⟩ <;>
    try exact absurd h (by decide)
  · exact ⟨seqOf [0,3,5,5,5,5,5,5,5,6,0], seqOf [0,3,5,5,5,6,0,3,5,6,0], by decide +kernel⟩
  · exact ⟨seqOf [0,3,5,5,5,5,5,5,6,0,3], seqOf [0,3,5,5,6,0,3,5,6,0,3], by decide +kernel⟩
  · exact ⟨seqOf [0,3,5,5,5,5,5,5,5,5,5], seqOf [0,3,5,5,5,5,5,6,0,3,5], by decide +kernel⟩
  · exact ⟨seqOf [0,3,5,5,5,5,5,5,5,5,6], seqOf [0,3,5,5,5,5,6,0,3,5,6], by decide +kernel⟩
  · exact ⟨seqOf [1,7,4,2,1,7,4,2,2,2,1], seqOf [1,7,4,2,2,1,7,4,2,2,1], by decide +kernel⟩
  · exact ⟨seqOf [1,7,4,2,1,7,4,2,2,2,2], seqOf [1,7,4,2,2,1,7,4,2,2,2], by decide +kernel⟩
  · exact ⟨seqOf [1,7,4,2,1,7,4,2,1,7,4], seqOf [1,7,4,2,2,2,2,2,1,7,4], by decide +kernel⟩
  · exact ⟨seqOf [1,7,4,2,1,7,4,2,2,1,7], seqOf [1,7,4,2,2,1,7,4,2,1,7], by decide +kernel⟩
  · exact ⟨seqOf [2,1,7,4,2,1,7,4,2,2,1], seqOf [2,1,7,4,2,2,1,7,4,2,1], by decide +kernel⟩
  · exact ⟨seqOf [2,1,7,4,2,1,7,4,2,2,2], seqOf [2,1,7,4,2,2,1,7,4,2,2], by decide +kernel⟩
  · exact ⟨seqOf [2,1,7,4,2,2,2,2,1,7,4], seqOf [2,2,1,7,4,2,2,2,1,7,4], by decide +kernel⟩
  · exact ⟨seqOf [2,1,7,4,2,1,7,4,2,1,7], seqOf [2,1,7,4,2,2,2,2,2,1,7], by decide +kernel⟩
  · exact ⟨seqOf [3,5,5,5,5,5,5,5,5,6,0], seqOf [3,5,5,5,5,6,0,3,5,6,0], by decide +kernel⟩
  · exact ⟨seqOf [3,5,5,5,5,5,5,5,6,0,3], seqOf [3,5,5,5,6,0,3,5,6,0,3], by decide +kernel⟩
  · exact ⟨seqOf [3,5,5,5,5,5,5,5,5,5,5], seqOf [3,5,5,5,5,5,5,6,0,3,5], by decide +kernel⟩
  · exact ⟨seqOf [3,5,5,5,5,5,5,5,5,5,6], seqOf [3,5,5,5,5,5,6,0,3,5,6], by decide +kernel⟩
  · exact ⟨seqOf [4,2,1,7,4,2,1,7,4,2,1], seqOf [4,2,1,7,4,2,2,2,2,2,1], by decide +kernel⟩
  · exact ⟨seqOf [4,2,1,7,4,2,1,7,4,2,2], seqOf [4,2,1,7,4,2,2,1,7,4,2], by decide +kernel⟩
  · exact ⟨seqOf [4,2,1,7,4,2,2,2,1,7,4], seqOf [4,2,2,1,7,4,2,2,1,7,4], by decide +kernel⟩
  · exact ⟨seqOf [4,2,1,7,4,2,2,2,2,1,7], seqOf [4,2,2,1,7,4,2,2,2,1,7], by decide +kernel⟩
  · exact ⟨seqOf [5,5,5,5,5,5,5,5,5,6,0], seqOf [5,5,5,5,5,6,0,3,5,6,0], by decide +kernel⟩
  · exact ⟨seqOf [5,5,5,5,5,5,5,5,6,0,3], seqOf [5,5,5,5,6,0,3,5,6,0,3], by decide +kernel⟩
  · exact ⟨seqOf [5,5,5,5,5,5,5,5,5,5,5], seqOf [5,5,5,5,5,5,5,6,0,3,5], by decide +kernel⟩
  · exact ⟨seqOf [5,5,5,5,5,5,5,5,5,5,6], seqOf [5,5,5,5,5,5,6,0,3,5,6], by decide +kernel⟩
  · exact ⟨seqOf [6,0,3,5,5,5,5,5,5,6,0], seqOf [6,0,3,5,5,6,0,3,5,6,0], by decide +kernel⟩
  · exact ⟨seqOf [6,0,3,5,5,5,5,5,6,0,3], seqOf [6,0,3,5,6,0,3,5,6,0,3], by decide +kernel⟩
  · exact ⟨seqOf [6,0,3,5,5,5,5,5,5,5,5], seqOf [6,0,3,5,5,5,5,6,0,3,5], by decide +kernel⟩
  · exact ⟨seqOf [6,0,3,5,5,5,5,5,5,5,6], seqOf [6,0,3,5,5,5,6,0,3,5,6], by decide +kernel⟩
  · exact ⟨seqOf [7,4,2,1,7,4,2,2,2,2,1], seqOf [7,4,2,2,1,7,4,2,2,2,1], by decide +kernel⟩
  · exact ⟨seqOf [7,4,2,1,7,4,2,1,7,4,2], seqOf [7,4,2,1,7,4,2,2,2,2,2], by decide +kernel⟩
  · exact ⟨seqOf [7,4,2,1,7,4,2,2,1,7,4], seqOf [7,4,2,2,1,7,4,2,1,7,4], by decide +kernel⟩
  · exact ⟨seqOf [7,4,2,1,7,4,2,2,2,1,7], seqOf [7,4,2,2,1,7,4,2,2,1,7], by decide +kernel⟩

theorem replace_walk (u : ℕ → State) (h : ∀ i, i < 10 → legal (u i) (u (i+1))) :
    ∃ v, Valid (u 0) (u 10) v ∧ ∃ i : Fin 11, v i.val ≠ u i.val := by
  have P (i) (hi : i ≤ 10) : (u 0).par = (u i).par := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (same_par _ _ (h i hi))
  obtain ⟨v,w,hv,hw,i,d⟩ := alternatives _ _ (P 10 le_rfl)
  by_cases e : v i.val = u i.val
  · exact ⟨w,hw,i,fun k => d (e.trans k.symm)⟩
  exact ⟨v,hv,i,e⟩

end TriangleFree.Graph.Visible

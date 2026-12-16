-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireFinish
public import TriangleFree.WireCompileAligned
public import TriangleFree.WireEdgeLocal
public import TriangleFree.WireCloseLocal

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Graph Finset
open scoped Classical
variable {n m : ℕ} {D : Panel n} {G : Graph n m} {M : Word m} {w : Vec m}

/-- Data still to be supplied by the comparison on the original stars.
A hub can delegate individual unpriced terminals to their book readers.
Physical sites and auxiliary edges always read their own signals. -/
structure Routing (D : Panel n) (G : Graph n m) where
  source : D.Pin → D.I
  signal : Transcript n m → (D.complete G).Pin → ℚ
  send : D.I → D.I → Transcript n m → ℚ

namespace Routing
variable (R : D.Routing G) (L : D.Layout G w)

noncomputable def reader : (D.complete G).Pin → (D.complete G).I
  | ⟨.inl (.inl v),i⟩ => .inl (.inl (R.source ⟨v,i⟩))
  | ⟨.inl (.inr u),_⟩ => .inl (.inr u)
  | ⟨.inr v,_⟩ => .inr v

def transfer : Layout.ClosedIndex D m → Layout.ClosedIndex D m → Transcript n m → ℚ
  | .inl (.inl i),.inl (.inl j) => R.send i j
  | _,_ => 0

noncomputable def charge (M : Word m) (i : D.I) (x : Transcript n m) : ℚ :=
  (∑ e, L.coeff i e * (bit (reported x e) - bit (M e))) + ∑ j, R.send i j x

noncomputable def credit (M : Word m) : Layout.ClosedIndex D m → Transcript n m → ℚ
  | .inl (.inl i) => R.charge L M i
  | _ => 0

noncomputable def charts (M : Word m) : (D.complete G).Charts G M w where
  B := L.finish.B
  C := L.finish.C
  bd := L.finish.bd
  see v p := R.reader p = v
  signal _ := R.signal
  reader := R.reader
  part _ _ _ _ := 0
  coeff := L.finish.coeff
  total := L.finish.total
  cover := L.finish.cover
  credit := R.credit L M
  transfer := R.transfer

theorem credit_eq (M : Word m) (i : Layout.ClosedIndex D m) (x : Transcript n m) :
    (∑ e, L.costs i e * (bit (reported x e) - bit (M e))) +
      ∑ j : Layout.ClosedIndex D m, R.transfer i j x = R.credit L M i x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  rcases i with (v|u)|i
  · change (∑ e, L.coeff v e * (bit (reported x e) - bit (M e))) +
      (((∑ j, R.send v j x) + (∑ _ : Fin m ⊕ Fin n ⊕ Fin n, (0 : ℚ))) +
        ∑ _ : Fin (n+n), (0 : ℚ)) = R.charge L M v x
    rw [sum_const_zero,sum_const_zero,add_zero,add_zero]
    rfl
  all_goals simp [Layout.costs,transfer,credit]

structure Compatible (M : Word m) : Prop where
  paired : ∀ z, G.Admissible M z → ∀ p x y,
    (R.charts L M).Sees (R.reader p) x z →
    (R.charts L M).Sees (R.reader ((D.complete G).mate p)) y z →
      R.signal y ((D.complete G).mate p) = -R.signal x p
  reverse : ∀ z, G.Admissible M z → ∀ i j x y,
    G.Completed M (L.B i) (L.C i) x z → G.Completed M (L.B j) (L.C j) y z →
      R.send i j x = -R.send j i y

theorem aligned (ok : R.Compatible L M) : (R.charts L M).Aligned := by
  refine ⟨?_,ok.paired,fun i x _ => (R.credit_eq L M i x).le,?_⟩
  · intro z _ p c see x y hx hy
    change R.reader p = c at see
    subst c
    exact congrArg (fun t => R.signal t p) ((R.charts L M).sees_unique hx hy)
  intro z hz i j x y hx hy
  change R.transfer i j x = -R.transfer j i y
  rcases i with (i|u)|v <;> rcases j with (j|s)|t
  · exact ok.reverse z hz i j x y hx hy
  all_goals exact (neg_zero : -(0 : ℚ) = 0).symm

end Routing
end TriangleFree.Wiring.Panel

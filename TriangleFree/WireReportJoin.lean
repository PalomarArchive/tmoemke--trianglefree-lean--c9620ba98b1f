-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireReportBase

@[expose] public section

namespace TriangleFree.Wiring.Panel.Layout
open Graph Finset
open scoped Classical
variable {n m k p : ℕ} {H : Graph n m} {G : Graph n k} {N : Graph n p}
    {D Q : Panel n} {w : Vec m} {F : Finset (Fin m)}
    {inc : Fin p → Fin m} {page : N.Page → H.Page}
    {M : Word k} {edge : Fin m → Fin k}
    {A : D.State} {Z : Q.State}

def joinTransfer (D Q : Panel n) (s : D.I → D.I → Transcript n k → ℚ)
    (t : Q.I → Q.I → Transcript n k → ℚ) :
    (D.join Q).I → (D.join Q).I → Transcript n k → ℚ
  | .inl i, .inl j => s i j
  | .inr i, .inr j => t i j
  | _, _ => fun _ => 0

variable {s : D.I → D.I → Transcript n k → ℚ} {t : Q.I → Q.I → Transcript n k → ℚ}

theorem join_left (i : D.I) (x : Transcript n k) :
    (∑ j, joinTransfer D Q s t (.inl i) j x) = ∑ j, s i j x := by
  change (∑ j : D.I ⊕ Q.I, joinTransfer D Q s t (.inl i) j x) = _
  rw [Fintype.sum_sum_type]
  simp only [joinTransfer,sum_const_zero,add_zero]

theorem join_right (i : Q.I) (x : Transcript n k) :
    (∑ j, joinTransfer D Q s t (.inr i) j x) = ∑ j, t i j x := by
  change (∑ j : D.I ⊕ Q.I, joinTransfer D Q s t (.inr i) j x) = _
  rw [Fintype.sum_sum_type]
  simp only [joinTransfer,sum_const_zero,zero_add]

theorem report_prepend (cut : H.Cut F N inc page)
    {first : D.Layout H (fun e => if e ∈ F then w e else 0)}
    {rest : Q.Layout N (w ∘ inc)}
    {load : Word m → Fin n → ℚ}
    (balance : ∀ X v, load X v + N.degree (X ∘ inc) v = H.degree X v)
    (head : first.Bills A G M edge s load)
    (tail : rest.Report Z G M (edge ∘ inc) t) :
    (prepend (w := w) cut first rest).Report (D.pair Q A Z) G M edge (joinTransfer D Q s t) := by
  constructor
  · rintro (i|i) (j|j) x
    · exact head.cancel i j x
    · exact (neg_zero (G := ℚ)).symm
    · exact (neg_zero (G := ℚ)).symm
    exact tail.cancel i j x
  · rintro z ok (i|i) (j|j) x u
    · exact head.stable z ok i j x u
    · rfl
    · rfl
    exact tail.stable z ok i j x u
  intro x ok hx
  obtain ⟨B,hb,lb,gb⟩ := head.gain x ok hx
  obtain ⟨Y,hy,ly,gy⟩ := tail.gain x ok hx
  refine ⟨D.pair Q B Y,(D.pair_valid Q B Y).mpr ⟨hb,hy⟩,?_,?_⟩
  · intro v
    rw [D.pair_load,lb,ly]
    exact balance _ v
  rintro (i|i)
  · rw [join_left]
    exact gb i
  rw [join_right]
  change (∑ j, Function.extend inc (rest.coeff i) (fun _ => 0) j *
    (bit (reported x (edge j)) - bit (M (edge j)))) + _ ≤ _
  rw [extend_delta cut.inj]
  exact gy i

end TriangleFree.Wiring.Panel.Layout

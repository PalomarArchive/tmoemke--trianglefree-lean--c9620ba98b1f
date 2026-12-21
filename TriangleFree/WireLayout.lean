-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireGateStep
public import TriangleFree.WireTreeCredit
public import TriangleFree.WireSepCredit

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Graph Finset
open scoped Classical
variable {n m k q : ℕ}

/-- The two query sets and the fixed coefficient of every original edge
at each gate. All three are chosen before the local records. -/
structure Layout (D : Panel q) (G : Graph n m) (w : Vec m) where
  B : D.I → Finset (Fin n)
  C : D.I → Finset (Fin n)
  bd : ∀ i, 77 * (B i).card + 25 * (C i).card ≤ 154
  coeff : D.I → Vec m
  total : ∀ e, ∑ i, coeff i e = w e
  cover : ∀ i e, coeff i e ≠ 0 → (G.edge e).1 ∈ B i ∪ C i ∨ (G.edge e).2 ∈ B i ∪ C i

namespace Layout
variable {G : Graph n m} {H : Graph n k}
    {D Q : Panel n} {F : Finset (Fin m)} {w : Vec m}
    {edge : Fin k → Fin m} {page : H.Page → G.Page}

noncomputable def last (G : Graph n m) (T : Finset G.Page) (w : Vec m)
    (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val) :
    (separated G T w).Layout G w where
  B _ := ∅
  C := Separation.sites T
  bd i := by
    have h := Separation.sites_bound T i
    simp only [card_empty]
    omega
  coeff := Separation.coeff T id w
  total e := (Separation.coeff_sum T id w Function.injective_id sep e).trans
    (ite_eq_left (by simp))
  cover _ _ h := .inl (mem_union_right _
    (Separation.cover (H := G) T id w (fun _ => rfl) h).1)

/-- Lift just the surviving coordinates. Repeated vertices use their
original names, even if a later family has different edge indices. -/
noncomputable def prepend (cut : G.Cut F H edge page)
    (first : D.Layout G (fun e => if e ∈ F then w e else 0))
    (rest : Q.Layout H (w ∘ edge)) : (D.join Q).Layout G w where
  B := Sum.elim first.B rest.B
  C := Sum.elim first.C rest.C
  bd := by rintro (v|v); exact first.bd v; exact rest.bd v
  coeff := Sum.elim first.coeff (fun v => Function.extend edge (rest.coeff v) (fun _ => 0))
  total e := by
    change (∑ i : D.I ⊕ Q.I, Sum.elim first.coeff (fun v => Function.extend edge (rest.coeff v) (fun _ => 0)) i e) = _
    rw [Fintype.sum_sum_type]
    change (∑ i, first.coeff i e) + (∑ i, Function.extend edge (rest.coeff i) (fun _ => 0) e) = _
    rw [first.total]
    by_cases h : e ∈ F
    · have off : ¬∃ i, edge i = e := by rintro ⟨i,rfl⟩; exact cut.outside i h
      simp only [h,↓reduceIte,Function.extend_apply' _ _ _ off,sum_const_zero,add_zero]
    obtain ⟨i,rfl⟩ := cut.onto e h
    simp only [h,↓reduceIte,cut.inj.extend_apply,rest.total,Function.comp_apply,zero_add]
  cover := by
    rintro (v|v) e h
    · exact first.cover v e h
    by_cases gone : e ∈ F
    · exact False.elim (h (Function.extend_apply' (rest.coeff v) (fun _ => 0) e
        (fun ⟨i,hi⟩ => cut.outside i (hi.symm ▸ gone))))
    obtain ⟨i,rfl⟩ := cut.onto e gone
    rw [← cut.same]
    exact rest.cover v i (fun zero => h ((cut.inj.extend_apply (rest.coeff v) (fun _ => 0) i).trans zero))

end Layout
end TriangleFree.Wiring.Panel

namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d : Fin m}

noncomputable def BookGates.layout (J : P.BookGates T own a b)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange) :
    J.panel.Layout G (fun e => if e ∈ P.removed T then P.w e else 0) where
  B := P.bookSites T
  C _ := ∅
  bd i := by
    have h := P.bookSites_card T i
    rw [card_empty]
    omega
  coeff := P.removedCoeff T own a b
  total := R.removedCoeff_sum l ev
  cover _ _ h := by simpa only [union_empty] using R.removedCoeff_cover l ev h

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldJoin

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy.Books
open Graph Finset Wiring BookPath Query
open scoped Classical
variable {n m k l : ℕ} {G : Graph n m} {M : Word m} {D E : Panel n} {H : Graph n k}
    {K : Graph n l} {w : Vec k} {F : Finset (Fin k)} {edge : Fin l → Fin k}
    {page : K.Page → H.Page} {ι : Fin k → Fin m}
    {b : Books D m} {t : Books E m} {Z : D.State} {Y : E.State}
    {keep : E.I → Prop} {R : G.TurnRule M} {s : Finset (Fin l)}

def active (D : Panel n) {E : Panel n} (keep : E.I → Prop) : (D.join E).I → Prop :=
  Sum.elim (fun _ => True) keep

def allGates (D : Panel n) (_ : D.I) : Prop := True

theorem sum_join (D E : Panel n) (keep : E.I → Prop) (v : Fin n) (a : (D.join E).Pin → ℚ) :
    (∑ q ∈ univ.filter (fun q : (D.join E).Pin =>
      (D.join E).outlet q = some v ∧ active D (E := E) keep q.1), a q) =
      (∑ q ∈ univ.filter (fun q : D.Pin => D.outlet q = some v ∧ allGates D q.1), a (D.leftPin E q)) +
      ∑ q ∈ univ.filter (fun q : E.Pin => E.outlet q = some v ∧ keep q.1), a (D.rightPin E q) := by
  simp only [sum_filter,Fintype.sum_sigma]
  exact Fintype.sum_sum_type (fun i : D.I ⊕ E.I => ∑ j : Fin (D.joinCell E i).width,
    if (D.join E).outlet ⟨i,j⟩ = some v ∧ active D (E := E) keep i then a ⟨i,j⟩ else 0)

variable (C : H.Cut F K edge page)
include C

theorem sum_cut (s : Finset (Fin l)) (u : Fin k → ℚ) :
    (∑ i ∈ (s.image edge)ᶜ, u i) = (∑ i ∈ F, u i) + ∑ i ∈ sᶜ, u (edge i) := by
  have eq : (s.image edge)ᶜ = F ∪ sᶜ.image edge := by
    ext i
    by_cases rem : i ∈ F
    · have off : i ∉ s.image edge := by
        rintro h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact C.outside j rem
      simp [rem,off]
    obtain ⟨j,rfl⟩ := C.onto i rem
    simp [C.inj.eq_iff,C.outside]
  have dis : Disjoint F (sᶜ.image edge) := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact C.outside j hi
  rw [eq,sum_union dis,sum_image C.inj.injOn]

theorem Stars.prepend (head : b.Stars R Z ι F (fun _ => True))
    (tail : t.Stars R Y (ι ∘ edge) sᶜ keep) :
    (b.join t).Stars R (D.pair E Z Y) ι (s.image edge)ᶜ (active D (E := E) keep) := by
  constructor
  · rintro v x z c ok ⟨i|i,j⟩ h a nz
    · exact head.unit c ok ⟨i,j⟩ h a nz
    exact tail.unit c ok ⟨i,j⟩ h a nz
  · intro v x z c ok
    rw [sum_join,sum_cut C]
    exact congrArg₂ (· + ·) (head.total c ok) (tail.total c ok)
  intro v x z c ok
  rw [sum_join,sum_cut C]
  exact congrArg₂ (· + ·) (head.changes c ok) (tail.changes c ok)

end TriangleFree.Forest.Stage.Assembly.Copy.Books

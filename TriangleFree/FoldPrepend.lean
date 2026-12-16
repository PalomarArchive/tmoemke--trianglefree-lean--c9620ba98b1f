-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldStars

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy.Books
open Graph Finset Wiring BookPath Query
open scoped Classical
variable {n m k l : ℕ} {G : Graph n m} {M : Word m} {D E : Panel n} {H : Graph n k}
    {K : Graph n l} {w : Vec k} {F : Finset (Fin k)} {edge : Fin l → Fin k}
    {page : K.Page → H.Page} {ι : Fin k → Fin m}
    {b : Books D m} {t : Books E m} {Z : D.State} {Y : E.State}
    {keep : E.I → Prop} {R : G.TurnRule M} {s : Finset (Fin l)}
    (C : H.Cut F K edge page)
    {L : D.Layout H (fun e => if e ∈ F then w e else 0)} {P : E.Layout K (w ∘ edge)}

/-- There are no transfers or wires from an earlier book to a later
one. Physical incidences and carried edge prices both use the same cut. -/
theorem Part.prepend (head : b.Part R L ι Z F (fun _ => True))
    (tail : t.Part R P (ι ∘ edge) Y sᶜ keep) :
    (b.join t).Part R (L.prepend C P) ι (D.pair E Z Y) (s.image edge)ᶜ
      (active D (E := E) keep) := by
  refine ⟨⟨?_,?_⟩,?_,?_,head.stars.prepend C tail.stars,?_⟩
  · rintro ⟨i|i,j⟩ live h
    · exact head.links.internal ⟨i,j⟩ live h
    exact tail.links.internal ⟨i,j⟩ live h
  · rintro ⟨i|i,j⟩ live v h
    · exact head.links.external ⟨i,j⟩ live v h
    exact tail.links.external ⟨i,j⟩ live v h
  · rintro z ok (i|i) (j|j) x y hx hy
    · exact head.reverse z ok i j x y hx hy
    · exact (neg_zero : -(0 : ℚ) = 0).symm
    · exact (neg_zero : -(0 : ℚ) = 0).symm
    exact tail.reverse z ok i j x y hx hy
  · rintro (i|i) (j|j) h
    · exact (h trivial).elim
    · rfl
    · rfl
    exact tail.idle i j h
  rintro (i|i) live
  · exact (head.gate i live).left C t P Y
  exact (tail.gate i live).right C b L Z

theorem Part.finish {b : Books D m} {L : D.Layout H w}
    {keep keep' : D.I → Prop} {gone gone' : Finset (Fin k)}
    (h : b.Part R L ι Z gone keep)
    (eq : ∀ i, keep i ↔ keep' i) (sets : gone = gone') :
    b.Part R L ι Z gone' keep' := by
  rw [← sets,← funext (fun i => propext (eq i))]
  exact h

end TriangleFree.Forest.Stage.Assembly.Copy.Books

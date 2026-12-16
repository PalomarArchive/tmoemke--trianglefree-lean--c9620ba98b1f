-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreePoint
public import TriangleFree.TurnMotion

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

/-- Book-end signal of a single original edge at a parity terminal.
A chord has two opposite copies of its physical sign in this book,
one at its true endpoint and one at the center of the page. -/
noncomputable def hubTerm (P : Model H β) (T : Finset (Fin n))
    (ι : Fin m → Fin k) (R : G.TurnRule M) (x : Transcript n k) (e : Fin m)
    (i : Fin n) (j : Fin m) : ℤ :=
  let s := fun t => R.signs x t false (Fin.castAdd 2 (ι j))
  if i ∈ ({(H.edge e).1,(H.edge e).2} : Finset (Fin n)) then
    -((P.fan T (Graph.single j) e i).card + ((Graph.single j e).toNat : ℤ)) * s i -
    ((P.routed T (Graph.single j) e).card : ℤ) *
      (s i - s (if i = (H.edge e).1 then (H.edge e).2 else (H.edge e).1))
  else 0

theorem hubTerm_link (h : H.Links e i u) :
    P.hubTerm T ι R x e i j =
      -((P.fan T (Graph.single j) e i).card + ((Graph.single j e).toNat : ℤ)) *
        R.signs x i false (Fin.castAdd 2 (ι j)) -
      ((P.routed T (Graph.single j) e).card : ℤ) *
        (R.signs x i false (Fin.castAdd 2 (ι j)) - R.signs x u false (Fin.castAdd 2 (ι j))) := by
  have ne := h.ne
  rcases h with h|h <;> simp only [hubTerm,h,mem_insert,mem_singleton,ne,
    or_true,true_or,↓reduceIte]

theorem hubTerm_miss (h : i ∉ ({(H.edge e).1,(H.edge e).2} : Finset (Fin n))) :
    P.hubTerm T ι R x e i j = 0 := ite_eq_right h

theorem joint_zero (same : ∀ t, H.edge t = G.edge (ι t))
    (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : i ∈ G.centers M (reported x) U V)
    (off : ¬(((H.edge j).1 = i ∨ (H.edge j).2 = i) ∧ M (ι j) ≠ reported x (ι j))) :
    R.signs x i false (Fin.castAdd 2 (ι j)) = 0 := by
  apply (R.size c ok hv false _).2
  rw [← not_ne_iff, G.star_changed (c.coherence ok) c.legal (answer_mem (c.queried hv)),← same]
  exact off

theorem hubTerm_zero (same : ∀ t, H.edge t = G.edge (ι t))
    (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hl : (H.edge e).1 ∈ G.centers M (reported x) U V)
    (hr : (H.edge e).2 ∈ G.centers M (reported x) U V)
    (off : M (ι j) = reported x (ι j)) :
    P.hubTerm T ι R x e i j = 0 := by
  have l := joint_zero (R := R) (j := j) same c ok hl fun h => h.2 off
  have r := joint_zero (R := R) (j := j) same c ok hr fun h => h.2 off
  by_cases inc : i ∈ ({(H.edge e).1,(H.edge e).2} : Finset (Fin n))
  · simp only [mem_insert,mem_singleton] at inc
    rcases inc with rfl|rfl
    · rw [hubTerm_link (H.links_edge e),l,r]; simp
    rw [hubTerm_link (H.links_edge e).symm,l,r]; simp
  exact hubTerm_miss inc

end TriangleFree.Forest.Model

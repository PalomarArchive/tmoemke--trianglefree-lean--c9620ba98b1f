-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackTrace

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m : ℕ}

namespace BookTrack
open TurnPath
variable (D : BookTrack n m) {A : Finset (Fin m)} {i j t : Fin m} {p : Fin (n+n)}

theorem start_apart (inj : Set.InjOn D.src A) (hi : D.index i ∈ A)
    (hj : D.index j ∈ A) (ne : i ≠ j) (si : Start D.step i) (sj : Start D.step j) :
    D.f i ≠ D.f j := by
  intro eq
  apply ne
  exact D.regular.unique_start
    (inj hi hj ((D.regular.begin_eq D.f rfl si).trans
      (eq.trans (D.regular.begin_eq D.f rfl sj).symm))) si sj

theorem finish_apart (inj : Set.InjOn D.dst A) (hi : D.index i ∈ A)
    (hj : D.index j ∈ A) (ne : i ≠ j) (si : Finish D.step i) (sj : Finish D.step j) :
    D.g i ≠ D.g j := by
  intro eq
  apply ne
  exact D.regular.unique_finish
    (inj hi hj ((D.regular.end_eq D.f D.g rfl si).trans
      (eq.trans (D.regular.end_eq D.f D.g rfl sj).symm))) si sj

def Exposed (p : Fin (n+n)) (i : Fin m) :=
  (Start D.step i ∧ D.f i = p) ∨ (Finish D.step i ∧ D.g i = p)

theorem exposed_limit (src : Set.InjOn D.src A) (dst : Set.InjOn D.dst A)
    (hi : D.index i ∈ A) (hj : D.index j ∈ A) (ht : D.index t ∈ A)
    (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t)
    (ei : D.Exposed p i) (ej : D.Exposed p j) (et : D.Exposed p t) : False := by
  rcases ei with a|a <;> rcases ej with b|b <;> rcases et with c|c
  all_goals first
    | exact D.start_apart src hi hj ij a.1 b.1 (a.2.trans b.2.symm)
    | exact D.start_apart src hi ht it a.1 c.1 (a.2.trans c.2.symm)
    | exact D.start_apart src hj ht jt b.1 c.1 (b.2.trans c.2.symm)
    | exact D.finish_apart dst hi hj ij a.1 b.1 (a.2.trans b.2.symm)
    | exact D.finish_apart dst hi ht it a.1 c.1 (a.2.trans c.2.symm)
    | exact D.finish_apart dst hj ht jt b.1 c.1 (b.2.trans c.2.symm)

end BookTrack

end TriangleFree.Forest.Model

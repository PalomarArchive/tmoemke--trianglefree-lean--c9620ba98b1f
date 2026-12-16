-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Continuation
public import TriangleFree.NextZero
public import TriangleFree.Installation

@[expose] public section

/-!
Installing the second row on the original variables. The new row is
distinct, and every test in it vanishes on an attained maximizing lift
at the current prices. The first charge can remain strictly positive.
-/
namespace TriangleFree.Search.FirstCycle.NextCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G H K : Table n m ℝ}
    {D : Finset (Port n m)} {W : Wires n m} {B : FirstCycle W S G D}
    (N : B.NextCycle H)

noncomputable def row : Row n m :=
  Finset.univ.biUnion (B.nextOut H N.U N.i N.trace)

/-- A visit to the center is followed by a real visit. -/
theorem has_site : ∃ j, (N.trace.C.left j).isLeft = true := by
  let j : Fin N.trace.k := ⟨0,N.trace.positive⟩
  by_cases h : (N.trace.C.left j).isLeft = true
  · exact ⟨j,h⟩
  obtain ⟨r,s,_,hs,_⟩ := B.center_visit H N.U N.i N.trace j h
  refine ⟨CycleOdd.next j,?_⟩
  rw [← N.trace.C.wire,hs]
  rfl

theorem fresh : ∃ t ∈ N.row, t ∉ B.C.visible B.word := by
  obtain ⟨j,h⟩ := N.has_site
  have recipe := B.next_recipe H N.U N.i N.trace
  refine ⟨_,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩,recipe.fresh h⟩
  rw [(recipe.site j h).2.2.2.2]
  exact Finset.mem_singleton_self _

theorem distinct : N.row ≠ B.C.markSet B.word := by
  obtain ⟨t,mem,new⟩ := N.fresh
  intro eq
  rw [eq] at mem
  exact new (Finset.mem_union_left _ mem)

theorem history :
    ∃ V, Edit (B.C.visible B.word) V ∧ (∀ t ∈ V, t.2.1.Nonempty) ∧
      History W (insert N.row {B.C.markSet B.word}) V := by
  obtain ⟨V,edit,_,step⟩ := (B.next_recipe H N.U N.i N.trace).install
  exact ⟨V,edit,edit.nonempty_support B.label_size,step⟩

theorem valid : ValidRows W (insert N.row {B.C.markSet B.word}) := by
  obtain ⟨_,_,_,hist⟩ := N.history
  exact hist.valid.1

theorem zero (Y : Assignment n m) (proj : B.C.firstProject B.word B.same Y = N.U)
    (t : Test n m) (mem : t ∈ N.row) : readTest Y t = 0 :=
  B.next_zero H N.U N.i N.trace N.others Y proj t mem

variable {π σ : Port n m → ℝ} {fee : ℝ} (N : B.NextCycle (B.adjusted σ fee))

/-- The newly installed row cuts off a maximizing lift at the old prices.
Every assignment agreeing on the original wires has odd row parity. -/
theorem violated (eq : priced K ∅ π 0 = G) (paid : B.Paid σ fee) :
    ∃ Y, (∀ v, MaxWord (S v)
        (priced K {B.C.markSet B.word} (π + σ) (fun _ => fee) v) (Y v)) ∧
      B.C.firstProject B.word B.same Y = N.U ∧ (∀ t ∈ N.row, readTest Y t = 0) ∧
      ¬ Agrees W Y := by
  have fiber := B.C.first_priced_fiber B.word B.same S K π σ fee paid.frozen
  rw [eq] at fiber
  choose Y best proj _ using fun v => (fiber v).lift (N.peak v)
  have project : B.C.firstProject B.word B.same Y = N.U := funext proj
  refine ⟨Y,best,project,N.zero Y project,?_⟩
  intro agree
  obtain ⟨t,ht,one⟩ := row_has_one (N.valid.2 _ (Finset.mem_insert_self _ _)) agree
  exact zero_ne_one ((N.zero Y project t ht).symm.trans one)

end TriangleFree.Search.FirstCycle.NextCycle

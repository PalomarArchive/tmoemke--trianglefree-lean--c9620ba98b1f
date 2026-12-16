-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TwoRows
public import TriangleFree.NextRead
public import TriangleFree.RowPayment

@[expose] public section

/-!
Projecting twice and then paying the second row has exactly the
same value, at every projected word, as paying both rows on the
original gate and taking the maximum over the composite fiber.
-/
namespace TriangleFree.Search.FirstCycle.NextCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G K : Table n m ℝ}
    {D : Finset (Port n m)} {W : Wires n m} {B : FirstCycle W S G D}
    {π σ : Port n m → ℝ} {fee : ℝ} (N : B.NextCycle (B.adjusted σ fee))

noncomputable def project (v : Fin n) : Word m → Word m :=
  B.nextProj _ N.U N.i N.trace v ∘ B.C.firstProj B.word B.same v

noncomputable def score : Table n m ℝ :=
  B.nextScore _ N.U N.i N.trace

theorem domain (v : Fin n) :
    (S v).image (N.project v) = B.nextDom _ N.U N.i N.trace v := by
  rw [nextDom,dom,CycleOdd.Trace.firstDomain,Finset.image_image]
  rfl

theorem reads : Reads N.row N.project := by
  intro t ht
  obtain ⟨a,ha⟩ := B.next_read _ N.U N.i N.trace t ht
  exact ⟨a,fun X => ha (fun _ => X)⟩

theorem fiber (eq : priced K ∅ π 0 = G) (paid : B.Paid σ fee) (v : Fin n) :
    FiberMax (S v) (priced K {B.C.markSet B.word} (π + σ) (fun _ => fee) v)
      (N.project v) (N.score v) := by
  have first := B.C.first_priced_fiber B.word B.same S K π σ fee paid.frozen v
  rw [eq] at first
  exact first.comp (B.next_fiber _ N.U N.i N.trace v)

/-- All the same coordinates work for every charge. Exchange is a
property of the projected table even if the table on the original
gate with the two row fees does not satisfy exchange. -/
theorem reprice (eq : priced K ∅ π 0 = G) (paid : B.Paid σ fee) :
    ∃ p : Fin n → Prices ℝ m, ∀ (b : ℝ) (v : Fin n),
      FiberMax (S v)
        (priced K (insert N.row {B.C.markSet B.word}) (π + σ)
          (fun r => if r = N.row then b else fee) v)
        (N.project v) (adjust (N.score v) (b • p v)) ∧
      Exchange ((S v).image (N.project v)) (adjust (N.score v) (b • p v)) := by
  obtain ⟨p,hp⟩ := N.reads.reprice (fun h => N.distinct (Finset.mem_singleton.mp h))
    (N.fiber eq paid)
  refine ⟨p,fun b v => ⟨hp b v,?_⟩⟩
  rw [N.domain]
  exact exchange_adjust (B.next_exchange _ N.U N.i N.trace (B.adjusted_exchange σ fee) v) _

end TriangleFree.Search.FirstCycle.NextCycle

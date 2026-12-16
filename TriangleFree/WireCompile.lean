-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePadWords

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual
open scoped Classical
variable {n : ℕ} (P : Panel n)

/-- All internal equalities are retained. For an open panel this says
nothing about the bits at its free terminals until they are connected. -/
theorem encode_feasible {X : P.State} (hx : P.Valid X) :
    Dual.Feasible P.wires P.domain (P.encode X) := by
  constructor
  · intro v
    obtain ⟨i,rfl⟩ := P.index.surjective v
    rw [domain_index,encode_index]
    exact mem_image_of_mem _ (hx.1 i)
  intro q
  by_cases h : ∃ p, P.port p = q
  · obtain ⟨p,rfl⟩ := h
    rw [rev_port,encode_port,encode_port]
    exact hx.2 p
  rw [P.rev_padding h]

theorem decode_valid {A : Assignment P.gates P.arity} (h : Dual.Feasible P.wires P.domain A) :
    P.Valid (P.decode A) := by
  refine ⟨fun i => (P.decode_mem h.1 i).1,fun p => ?_⟩
  have e := h.2 (P.port p)
  rwa [P.rev_port] at e

theorem encode_iff (X : P.State) :
    Dual.Feasible P.wires P.domain (P.encode X) ↔ P.Valid X := by
  refine ⟨fun h => ?_,P.encode_feasible⟩
  simpa only [P.decode_encode] using P.decode_valid h

theorem eval_decode (A : Assignment P.gates P.arity) :
    Dual.eval A P.table = P.score (P.decode A) := by
  rw [Dual.eval,← Equiv.sum_comp P.index,score]
  exact sum_congr rfl fun i _ => P.table_index i _

theorem eval_encode (X : P.State) : Dual.eval (P.encode X) P.table = P.score X := by
  rw [P.eval_decode,P.decode_encode]

/-- Every optimum of the panel induces a genuine optimum of the finite
uniform-arity wired system with the same score. -/
theorem compile_optimal {X : P.State} (hx : P.Valid X)
    (best : ∀ Y, P.Valid Y → P.score Y ≤ P.score X) :
    (∀ v, Exchange (P.domain v) (P.table v)) ∧
    Dual.Feasible P.wires P.domain (P.encode X) ∧
    (∀ A, Dual.Feasible P.wires P.domain A →
      Dual.eval A P.table ≤ Dual.eval (P.encode X) P.table) ∧
    Dual.eval (P.encode X) P.table = P.score X := by
  refine ⟨P.exchange,P.encode_feasible hx,?_,P.eval_encode X⟩
  intro A h
  rw [P.eval_encode,P.eval_decode]
  exact best _ (P.decode_valid h)

end TriangleFree.Wiring.Panel

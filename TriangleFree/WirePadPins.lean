-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePad

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual
open scoped Classical
variable {n : ℕ} (P : Panel n)

abbrev gates : ℕ := Fintype.card P.I

noncomputable def arity : ℕ := univ.sup fun i => (P.cell i).width

theorem fits (i : P.I) : (P.cell i).width ≤ P.arity :=
  le_sup (f := fun i => (P.cell i).width) (mem_univ i)

noncomputable def index : P.I ≃ Fin P.gates := Fintype.equivFin _

noncomputable def port (p : P.Pin) : Port P.gates P.arity :=
  (P.index p.1, Fin.castLE (P.fits _) p.2)

theorem port_injective : Function.Injective P.port := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  have same : i = j := P.index.injective (congrArg Prod.fst eq)
  subst j
  have val := congrArg (fun p : Port P.gates P.arity => p.2.val) eq
  have uv : u = v := Fin.ext val
  rw [uv]

noncomputable def connect (q : Port P.gates P.arity) : Port P.gates P.arity :=
  if h : ∃ p, P.port p = q then P.port (P.mate h.choose) else q

theorem connect_port (p : P.Pin) : P.connect (P.port p) = P.port (P.mate p) := by
  have h : ∃ q, P.port q = P.port p := ⟨p,rfl⟩
  rw [connect,dite_eq_left h,P.port_injective h.choose_spec]

theorem connect_padding {q : Port P.gates P.arity} (pad : ¬∃ p, P.port p = q) :
    P.connect q = q := by rw [connect,dite_eq_right pad]

noncomputable def wires : Wires P.gates P.arity where
  rev := P.connect
  inv q := by
    by_cases h : ∃ p, P.port p = q
    · obtain ⟨p,rfl⟩ := h
      rw [connect_port,connect_port,P.inv]
    rw [P.connect_padding h,P.connect_padding h]

theorem rev_port (p : P.Pin) : P.wires.rev (P.port p) = P.port (P.mate p) :=
  P.connect_port p

theorem rev_padding {q : Port P.gates P.arity} (pad : ¬∃ p, P.port p = q) :
    P.wires.rev q = q := P.connect_padding pad

theorem port_iff (i : P.I) (j : Fin P.arity) :
    (∃ p, P.port p = (P.index i,j)) ↔ j.val < (P.cell i).width := by
  constructor
  · rintro ⟨⟨k,u⟩,eq⟩
    have same : k = i := P.index.injective (congrArg Prod.fst eq)
    subst k
    have eqv : u.val = j.val := congrArg (fun p : Port P.gates P.arity => p.2.val) eq
    rw [← eqv]
    exact u.isLt
  intro small
  exact ⟨⟨i,⟨j.val,small⟩⟩,rfl⟩

end TriangleFree.Wiring.Panel

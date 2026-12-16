-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkChainBase

@[expose] public section

namespace TriangleFree.Graph
open Finset Signs
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k}
    {ι : Fin k → Fin m} {M : Word m} {D : Finset (Fin k)}

namespace StepRule
variable (Q : H.StepRule ι M D)

/-- The lifted request relation remembers exactly the original edges
corresponding to a local pair. -/
def lifted (K : TurnKey n m) (v : Fin n) (i j : Fin m) : Prop :=
  ∃ e f, ι e = i ∧ ι f = j ∧ Q.pair K v e f

theorem lifted_pair (inj : Function.Injective ι) (K : TurnKey n m) (v : Fin n) :
    Prescription (Q.lifted K v) := by
  constructor
  · rintro _ _ ⟨e,f,rfl,rfl,h⟩
    exact ⟨f,e,rfl,rfl,(Q.pairs K v).swap h⟩
  · rintro _ _ ⟨e,f,rfl,rfl,h⟩ eq
    exact (Q.pairs K v).free h (inj eq)
  rintro _ _ _ ⟨e,f,rfl,rfl,h⟩ ⟨g,b,eq,rfl,h'⟩
  have eg := inj eq
  subst g
  exact congrArg ι ((Q.pairs K v).unique h h')

def liftRule (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i)) :
    G.TurnRule M where
  pair := Q.lifted
  pairs := Q.lifted_pair inj
  valid K v _ _ := by
    rintro ⟨e,f,rfl,rfl,h⟩
    rw [← same]
    exact Q.valid K v e f h

def Held (R : G.TurnRule M) : Prop :=
  ∀ K v e f, Q.pair K v e f → R.pair K v (ι e) (ι f)

theorem lift_held (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i)) :
    Q.Held (Q.liftRule inj same) :=
  fun _ _ e f h => ⟨e,f,rfl,rfl,h⟩

end StepRule

namespace TurnRule
variable (R S : G.TurnRule M)

/-- Inclusion of requests for every original key and vertex. -/
def Keeps : Prop := ∀ K v i j, S.pair K v i j → R.pair K v i j

def Apart : Prop := ∀ K v i j k, R.pair K v i j → S.pair K v i k → False

def join (apart : R.Apart S) : G.TurnRule M where
  pair K v i j := R.pair K v i j ∨ S.pair K v i j
  pairs K v := by
    constructor
    · exact fun h => h.imp (R.pairs K v).swap (S.pairs K v).swap
    · exact fun h => h.elim (R.pairs K v).free (S.pairs K v).free
    rintro i j k (h|h) (g|g)
    · exact (R.pairs K v).unique h g
    · exact (apart K v i j k h g).elim
    · exact (apart K v i k j g h).elim
    exact (S.pairs K v).unique h g
  valid K v i j h := h.elim (R.valid K v i j) (S.valid K v i j)

theorem join_left (apart : R.Apart S) : (R.join S apart).Keeps R :=
  fun _ _ _ _ h => .inl h

theorem join_right (apart : R.Apart S) : (R.join S apart).Keeps S :=
  fun _ _ _ _ h => .inr h

end TurnRule
end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftBase
public import TriangleFree.SignPair

@[expose] public section

namespace TriangleFree.Graph
open Finset
variable {n m : ℕ}

def edgeShift (G : Graph n m) (X Y : Word m) (e : Fin m) : Vec n :=
  fun i => G.incidence i e * (bit (X e) - bit (Y e))

def patch (X Y : Word m) (B : Finset (Fin m)) : Word m :=
  fun e => if e ∈ B then Y e else X e

structure Guard (G : Graph n m) (X Y : Word m) (E : Finset (Fin m))
    (R : Fin n → Fin m → Fin m → Prop) : Prop where
  pairs : ∀ v, Signs.Prescription (R v)
  turn : ∀ v e f, R v e f → e ∈ E ∧ f ∈ E ∧ G.incidence v e = 1 ∧
    G.incidence v f = 1 ∧ X e ≠ Y e ∧ X f = Y e ∧ Y f = X e

structure Packets (G : Graph n m) (T : Finset G.Page) (X Y : Word m)
    (B : Finset (Finset (Fin m))) : Prop where
  cover : B.biUnion id = univ
  disjoint : Set.PairwiseDisjoint (B : Set (Finset (Fin m))) id
  small : ∀ U ∈ B, Forest.Step (∑ e ∈ U, G.edgeShift X Y e)
  safe : ∀ D ⊆ B, G.Avoids T (patch X Y (D.biUnion id)) ∧ G.Avoids T (patch Y X (D.biUnion id))

def PacketLaw (G : Graph n m) (T : Finset G.Page) : Prop :=
  ∀ X Y, (∀ v, G.degree X v ≤ 2) → (∀ v, G.degree Y v ≤ 2) →
    G.Avoids T X → G.Avoids T Y → ∃ B, G.Packets T X Y B

end TriangleFree.Graph

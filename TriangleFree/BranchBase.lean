-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestLeaf
public import TriangleFree.PageSquare
public import TriangleFree.PageNegative

@[expose] public section

namespace TriangleFree.Forest

def holes {n : ℕ} (U : Finset (Fin n)) (i j : Fin n) : Vec n := del U - (slot i + slot j)

namespace Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} (P : Model G β)

def Hit (x : Word m × β) (e : Fin m) (K : G.Page) : Prop :=
  K ∈ P.T ∧ e ∈ K.val ∧ ∀ t ∈ K.val, put x.1 e true t = true

variable [Fintype β]

def Tree (U : Finset (Fin n)) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, ∃ V ⊆ U, ∃ W B L, P.Route i j V W B L

structure Tip (U : Finset (Fin n)) (i p : Fin n) (e : Fin m) : Prop where
  mem : i ∈ U
  parent : p ∈ U
  link : G.Links e i p
  good : P.Eligible e
  only : ∀ j ∈ U, P.Adj i j → j = p

noncomputable def fee (i p : Fin n) : ℚ := P.z i - P.rebate i p

def GoodPair (x : Word m × β) (i j : Fin n) : Prop :=
  (∀ e, G.Links e i j → P.Eligible e → x.1 e = false ∧ G.Avoids P.T (put x.1 e true)) ∧
  ∀ u, P.Adj i u → P.Adj u j → ∀ e f g, G.Links e i u → G.Links f u j →
    G.Links g i j → ∀ K ∈ P.T, K.val = {e,f,g} → x.1 g = false

noncomputable def extra (U : Finset (Fin n)) (x : Word m × β) (i j : Fin n) : ℚ :=
  P.pay x - P.opt (del U) - P.rho i j

def SafeBound (U : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ x, P.Valid (holes U i j) x → P.GoodPair x i j → P.extra U x i j ≤ 0

def HitBound (U : Finset (Fin n)) (i j : Fin n) : Prop :=
  ∀ x, P.Valid (holes U i j) x → ∀ e, G.Links e i j → P.Eligible e → x.1 e = false →
    ∀ K, P.Hit x e K → P.extra U x i j ≤ P.gain K

structure Settled (U : Finset (Fin n)) : Prop where
  price : ∀ i p e, P.Tip U i p e → P.opt (del (U.erase i)) = P.opt (del U) + P.fee i p
  safe : ∀ i ∈ U, ∀ j ∈ U, P.SafeBound U i j
  hit : ∀ i ∈ U, ∀ j ∈ U, P.HitBound U i j

end Model
end TriangleFree.Forest

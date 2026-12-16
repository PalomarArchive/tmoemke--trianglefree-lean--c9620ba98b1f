-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarSystem

@[expose] public section

/-! Compute the net from the two ends of each ordinary edge. The two
slack positions can never belong to a triangle component. -/
namespace TriangleFree.Graph
open Visible Finset
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}
    (L : Fin n → Fin n → Bool) (C : Finset (Fin n))

def scanDegree (M N : Word m) (x : Fin n) : ℕ :=
  (C.filter (fun y => L x y = true ∧ G.paint M x y = true)).card +
  (C.filter (fun y => L x y = true ∧ G.paint N x y = true)).card

def scanBlock : Finset (DLink n m) :=
  univ.filter fun p => (match p with
    | .inl (b,i) => !b && L (G.edge i).1 (G.edge i).2
    | .inr _ => false) = true

def scanNet (M : Word m) (x : Fin n) (a : Star m) : ℤ :=
  ∑ i with linkAt false x i ∈ G.scanBlock L, G.readSign (G.double M) x a false i

variable {L C} {R : Fin n → Fin n → Prop}
    (hl : (fun x y => L x y = true) = Link R A)

include hl

theorem scanDegree_eq (C : Finset (Fin n)) (M N : Word m) (x : Fin n) :
    G.scanDegree L C M N x = multi (G.paint M) (G.paint N) (Link R A) C x := by
  unfold scanDegree multi count
  rw [← hl]
  congr 2 <;> ext <;> simp only [mem_filter]

theorem scanBlock_eq : G.scanBlock L = G.block false R A := by
  ext p
  rcases p with ⟨b,i⟩|⟨v,t⟩
  · rw [block_mem,← hl]
    simp [scanBlock]
  simp [scanBlock,block_slack]

theorem scanNet_eq (M : Word m) (x : Fin n) (a : Star m) :
    G.scanNet L M x a = G.reportNet M R A x a := by
  rw [scanNet,G.scanBlock_eq hl,reportNet]

end TriangleFree.Graph

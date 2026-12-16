-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubTheorem
public import TriangleFree.OccupyBase
public import TriangleFree.ParitySites

@[expose] public section

/-! A book is a special case of a simple graph with a charge for each
full triangle and a concave price at each vertex. Slots record used
degree before taking parity at the two hubs. -/
namespace TriangleFree.Graph
open Finset Forest
open scoped Classical
variable {n m l : ℕ} (G : Graph n m)

def Filled (K : G.Page) (X : Word m) : Prop := ∀ t ∈ K.val, X t = true

noncomputable def toll (w : Vec m) (D : G.Page → ℚ) (η : Vec n) (X : Word m) : ℚ :=
  value w X - (∑ K, if G.Filled K X then D K else 0) -
    ∑ v, η v * max 0 (G.degree X v - 1)

def Slots (f : Fin l → Fin n) (A : Word l) (X : Word m) : Prop :=
  (∀ v, G.degree X v ≤ 2) ∧ G.degree X = Tag.load f A

noncomputable def slotSet (f : Fin l → Fin n) (A : Word l) : Finset (Word m) :=
  univ.filter (G.Slots f A)

noncomputable def terminalSet (f : Fin l → Fin n) : Finset (Word l) :=
  univ.filter fun A => (G.slotSet f A).Nonempty

noncomputable def terminalPay (f : Fin l → Fin n) (c : Word m → ℚ) (A : Word l) : ℚ :=
  if h : (G.slotSet f A).Nonempty then (G.slotSet f A).sup' h c else 0

def SwapAt (c : Word m → ℚ) : Prop :=
  ∀ (X Y : Word m), (∀ v, G.degree X v ≤ 2) → (∀ v, G.degree Y v ≤ 2) →
    ∀ v, G.degree X v < G.degree Y v →
    ∃ (U V : Word m) (z : Vec n), Forest.Step z ∧ EvenStep z ∧ Fits z (G.degree X - G.degree Y) ∧
      z v < 0 ∧ G.degree U = G.degree X - z ∧ G.degree V = G.degree Y + z ∧
      (∀ w, G.degree U w ≤ 2) ∧ (∀ w, G.degree V w ≤ 2) ∧ c X + c Y ≤ c U + c V

end TriangleFree.Graph

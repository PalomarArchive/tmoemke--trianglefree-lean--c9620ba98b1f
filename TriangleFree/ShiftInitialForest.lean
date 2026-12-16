-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftInitial
public import TriangleFree.ForestRoot

@[expose] public section

/-! Initial packet exchange fixes a priced forest for each covered
supporting objective. Only the chosen indispensable triangle family needs
the packet law. Shared-edge and root conclusions hold simultaneously. -/
namespace TriangleFree.Graph
open Forest
variable {n m : ℕ} (G : Graph n m) {M : Word m} {w : Vec m}

def PricedForest (M : Word m) (w : Vec m) (T : Finset G.Page) : Prop :=
  let R := Forest.Model.mk (vacuous n) T w
  R.opt 0 = value w M ∧
  (∀ X ∈ ties G.family M w, R.Valid 0 (X,()) ∧ R.pay (X,()) = R.opt 0) ∧
  R.Jump ∧ R.Laws ∧ R.SharedBound ∧
  (∀ K ∈ T, ∀ L ∈ T, K ≠ L → ∀ e ∈ K.val, e ∈ L.val → R.Strong e) ∧
  Forest.Model.Acyclic (fun i j => ∃ e, G.Links e i j ∧
    ∃ K ∈ T, ∃ L ∈ T, K ≠ L ∧ e ∈ K.val ∧ e ∈ L.val) ∧
  Forest.Model.Acyclic R.Adj ∧
  ∀ i, ∃ a b, Relation.EqvGen R.Adj i a ∧ R.Center a b ∧
    ∀ j, Relation.EqvGen R.Adj i j → R.Ascend j a ∨ R.Ascend j b

theorem packet_forest_of_indispensable
    (pack : ∀ T : Finset G.Page, let R := Forest.Model.mk (vacuous n) T w
      R.opt 0 = value w M → R.Indispensable → R.Slack → G.PacketLaw T)
    (hw : Best G.family w M) (hc : G.Covered M w) : ∃ T, G.PricedForest M w T := by
  obtain ⟨T,eq,ind,slack,tied,finish⟩ := Forest.Model.graph_forest hw hc
  have law := pack T eq ind slack
  obtain ⟨rules,acyclic,roots⟩ := finish (law.exchange w)
  refine ⟨T,eq,tied,law.jump w,rules,rules.sharedBound,?_,rules.shared_forest,acyclic,roots⟩
  intro K hk L hl ne e ek el
  exact Forest.Model.shared_strong _ rules.exchange ind hk hl ne ek el

theorem packet_forest (pack : ∀ T, G.PacketLaw T)
    (hw : Best G.family w M) (hc : G.Covered M w) : ∃ T, G.PricedForest M w T :=
  G.packet_forest_of_indispensable (fun T _ _ _ => pack T) hw hc

end TriangleFree.Graph

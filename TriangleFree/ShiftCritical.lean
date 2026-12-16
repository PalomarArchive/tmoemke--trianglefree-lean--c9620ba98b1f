-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarOutcome
public import TriangleFree.ShiftInitialForest
public import TriangleFree.ShiftConformal
public import TriangleFree.OccupyExchange

@[expose] public section

/-! No reservation-exchange assumptions remain on the initial graph.
The forest is chosen independently of the direction and is available for
every critical objective, including those with shared edges. -/
namespace TriangleFree.Graph
open Forest Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m} {w : Vec m}

theorem initial_exchange (T : Finset G.Page) (a : Vec m) :
    let R := Forest.Model.mk (vacuous n) T a
    R.Jump ∧ R.Exchange ∧ R.EvenExchange := by
  have move : (Forest.Model.mk (vacuous n) T a).Jump := (G.packet_law T).jump a
  exact ⟨move,move.exchange,move.evenExchange⟩

theorem initial_forest (hw : Best G.family w M) (hc : G.Covered M w) :
    ∃ T, G.PricedForest M w T := G.packet_forest G.packet_law hw hc

theorem forest_of_ready {T : Finset G.Page}
    (ready : (Forest.Model.mk (vacuous n) T w).Ready)
    (eq : (Forest.Model.mk (vacuous n) T w).opt 0 = value w M)
    (valid : ∀ X ∈ ties G.family M w, (Forest.Model.mk (vacuous n) T w).Valid 0 (X,())) :
    G.PricedForest M w T := by
  let R := Forest.Model.mk (vacuous n) T w
  obtain ⟨jump,ex,_⟩ := G.initial_exchange T w
  have rules : R.Laws := ⟨ex,ready.slack,ready.strict⟩
  refine ⟨eq,fun X h => ⟨valid X h,?_⟩,jump,rules,rules.sharedBound,?_,
    rules.shared_forest,rules.forest,rules.root⟩
  · change value w X + 0 = _
    rw [add_zero,eq]
    exact ((mem_ties _ _ _ _).mp h).2
  · intro K hK L hL ne e he hf
    exact R.shared_strong ex ready.strict hK hL ne he hf

theorem Critical.forest {G : Graph n m} (h : G.Critical k M w) :
    ∃ T : Finset G.Page, T.Nonempty ∧ (Forest.Model.mk (vacuous n) T w).Ready ∧
      G.PricedForest M w T := by
  obtain ⟨T,ne,ready,eq,valid⟩ := h.pages
  exact ⟨T,ne,ready,G.forest_of_ready ready eq valid⟩

theorem exact_iff_priced (hm : G.Feasible M) (hk : 3 ≤ k) :
    Exact G.family M (G.cone M (G.system k M)) ↔
      ∀ (a : Vec m) (T : Finset G.Page), G.Critical k M a → T.Nonempty →
        (Forest.Model.mk (vacuous n) T a).Ready → G.PricedForest M a T →
        ∀ P : Law (Fin n) (Star m) k, Sound (G.starSpec (G.Screen M)) P →
          dot a (gain (G.starSpec (G.Screen M)) M P.mass) ≤ 0 := by
  rw [G.exact_iff_no_violation hm hk]
  constructor
  · exact fun none a _ h _ _ _ P sound => le_of_not_gt fun pos => none ⟨a,P,h,sound,pos⟩
  · rintro finish ⟨a,P,h,sound,pos⟩
    obtain ⟨T,ne,ready,forest⟩ := h.forest
    exact pos.not_ge (finish a T h ne ready forest P sound)

end TriangleFree.Graph
namespace TriangleFree.Forest.Model
variable {n m l : ℕ} {β : Type} [Fintype β] {G : Graph n m} {P : Model G β}

theorem Ready.encoded_laws (h : P.Ready) (p : Tag.Encoding P.O l) :
    P.Laws ∧ P.EvenExchange ∧ P.SharedBound ∧ Acyclic P.Adj ∧
      (∀ i, ∃ a b, Relation.EqvGen P.Adj i a ∧ P.Center a b ∧
        ∀ j, Relation.EqvGen P.Adj i j → P.Ascend j a ∨ P.Ascend j b) := by
  obtain ⟨ex,even⟩ := P.encoded_exchange p
  have laws : P.Laws := ⟨ex,h.slack,h.strict⟩
  exact ⟨laws,even,laws.sharedBound,laws.forest,laws.root⟩

end TriangleFree.Forest.Model

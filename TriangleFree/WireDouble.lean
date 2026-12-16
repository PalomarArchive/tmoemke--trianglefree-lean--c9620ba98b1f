-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireDoubleAux

@[expose] public section

/-! Complete an open panel by a second, unrestricted graph and two
slack wires per vertex. Only the original panel contributes to the
score. The mirror reading is tight on both sides, while the reverse
direction allows an arbitrary choice on the second side. -/
namespace TriangleFree.Wiring.Panel
open Graph.DoubleWord
variable {n m : ℕ} (P : Panel n) (G : Graph n m)

def auxiliary : Panel (n+n) :=
  (copyEdges G).join ((slackEdges n).join (slackEdges n))

def auxiliaryState (M : Word m) : (auxiliary G).State :=
  (copyEdges G).pair _ (copyState G M)
    ((slackEdges n).pair _ (slackState (slack₀ (G.double M))) (slackState (slack₁ (G.double M))))

theorem auxiliary_valid (M : Word m) : (auxiliary G).Valid (auxiliaryState G M) :=
  (pair_valid ..).mpr ⟨copy_valid G M,(pair_valid ..).mpr ⟨slack_valid _,slack_valid _⟩⟩

theorem auxiliary_score (Y : (auxiliary G).State) : (auxiliary G).score Y = 0 := by
  obtain ⟨X,U,rfl⟩ := (copyEdges G).unpair ((slackEdges n).join (slackEdges n)) Y
  obtain ⟨A,B,rfl⟩ := (slackEdges n).unpair (slackEdges n) U
  have c : (copyEdges G).score X = 0 := unpriced_edges _ _ _
  have a : (slackEdges n).score A = 0 := unpriced_edges _ _ _
  have b : (slackEdges n).score B = 0 := unpriced_edges _ _ _
  have e := (copyEdges G).pair_score ((slackEdges n).join (slackEdges n)) X
    ((slackEdges n).pair (slackEdges n) A B)
  rw [(slackEdges n).pair_score (slackEdges n) A B,c,a,b,add_zero,add_zero] at e
  exact e

theorem auxiliary_load_left (M : Word m) (v : Fin n) :
    (auxiliary G).load (auxiliaryState G M) (Fin.castAdd n v) = slack (G.double M) v := by
  simp only [auxiliary,auxiliaryState,pair_load,copy_zero,slack_load_left,zero_add,slack]

theorem auxiliary_load_right (M : Word m) (v : Fin n) :
    (auxiliary G).load (auxiliaryState G M) (Fin.natAdd n v) =
      G.degree M v + slack (G.double M) v := by
  simp only [auxiliary,auxiliaryState,pair_load,copy_load,slack_load_right,slack]

def doubled : Panel (n+n) := P.liftLeft.join (auxiliary G)

def mirror (M : Word m) (X : P.State) : (P.doubled G).State :=
  P.liftLeft.pair (auxiliary G) X (auxiliaryState G M)

theorem doubled_score (X : P.State) (Y : (auxiliary G).State) :
    (P.doubled G).score (P.liftLeft.pair (auxiliary G) X Y) = P.score X := by
  have e := P.liftLeft.pair_score (auxiliary G) X Y
  rw [auxiliary_score,add_zero] at e
  exact e

theorem mirror_valid {M : Word m} {X : P.State} (hm : G.Feasible M) (hx : P.Valid X)
    (load : ∀ i, P.load X i = G.degree M i) :
    (P.doubled G).Valid (P.mirror G M X) ∧ (∀ i, (P.doubled G).load (P.mirror G M X) i = 2) ∧
      (P.doubled G).score (P.mirror G M X) = P.score X := by
  refine ⟨(pair_valid ..).mpr ⟨hx,auxiliary_valid G M⟩,?_,P.doubled_score G X _⟩
  intro i
  refine Fin.addCases (fun v => ?_) (fun v => ?_) i
  · refine (P.liftLeft.pair_load (auxiliary G) X (auxiliaryState G M) _).trans ?_
    rw [P.liftLeft_load X v,load,auxiliary_load_left,G.slack_double hm]
  refine (P.liftLeft.pair_load (auxiliary G) X (auxiliaryState G M) _).trans ?_
  rw [P.liftLeft_zero X v,zero_add,auxiliary_load_right,G.slack_double hm]

theorem mirror_decode {Y : (P.doubled G).State} (hy : (P.doubled G).Valid Y)
    (sat : ∀ i, (P.doubled G).load Y i = 2) :
    ∃ X : P.State, P.Valid X ∧ (∀ i, P.load X i ≤ 2) ∧ (P.doubled G).score Y = P.score X := by
  obtain ⟨X,B,rfl⟩ := P.liftLeft.unpair (auxiliary G) Y
  have valid := (P.liftLeft.pair_valid (auxiliary G) X B).mp hy
  refine ⟨X,valid.1,?_,P.doubled_score G X B⟩
  intro i
  have eq := sat (Fin.castAdd n i)
  simp only [doubled,pair_load] at eq
  rw [P.liftLeft_load X i] at eq
  exact (le_add_of_nonneg_right ((auxiliary G).load_nonneg B (Fin.castAdd n i))).trans eq.le

end TriangleFree.Wiring.Panel

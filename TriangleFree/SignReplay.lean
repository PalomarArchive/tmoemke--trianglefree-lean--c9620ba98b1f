-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignRoute

@[expose] public section

/-!
One encoding before any comparison. The incidence signs used in every
answer are fixed. Any subsequent prescription of disjoint internal turns
can be completed by reorientation with exactly the same net data.
-/
namespace TriangleFree.Graph
open Signs Finset
variable {n m : ℕ} (G : Graph n m) {M N : DoubleWord n m}

def decoded (M : DoubleWord n m) (a : Fin n → Star m) : Signals n m :=
  fun b v i => G.readSign M v (a v) b i

theorem decoded_signOK (hN : G.DoubleFeasible N)
    (tags : Fin n → Fin 8 → Fin 3) (hz : G.incSign M N (G.decoded M (G.encodeStar hN tags)))
    (s : Finset (Fin n × Star m)) (agree : ∀ v a, (v,a) ∈ s → G.encodeStar hN tags v = a) :
    G.signOK M s := by
  constructor
  · intro v a ha b i
    rw [← agree v a ha, G.starSlots_encode]
    exact hz.active b v i
  · intro v a ha b i
    rw [← agree v a ha, G.starSlots_encode]
    exact hz.off b v i
  · intro b i a c ha hc
    rw [← agree _ a ha, ← agree _ c hc]
    exact hz.ordinary b i
  · intro v a ha t
    rw [← agree v a ha]
    exact hz.slack v t
  · intro v a ha b
    rw [← agree v a ha]
    exact hz.balance b v

variable {C : Type*} [Fintype C] [DecidableEq C] (π : DLink n m → C)

structure Replay (M N : DoubleWord n m) (u : Signals n m) : Prop where
  signed : G.incSign M N u
  nets : Labeling (G.componentDegree M N π) (G.bluePair N π) (componentNet π u)
  complete : ∀ R : DSite n → DLink n m → DLink n m → Prop,
    (∀ x, Prescription (R x)) → (∀ x e f, R x e f → π e = π f) →
    (∀ x i j, G.ChangeAt M N x i → G.ChangeAt M N x j → localTurn R x i j →
      G.tint M N x j = -G.tint M N x i) →
    ∃ z f, G.incSign M N z ∧ componentNet π z = componentNet π u ∧ G.Turns M N z f R

theorem replay_encode (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N)
    (small : ∀ c, (univ.filter fun x => Odd (G.componentDegree M N π c x)).card ≤ 2) :
    ∃ tags, G.Replay π M N (G.decoded M (G.encodeStar hN tags)) ∧
      ∀ s, (∀ v a, (v,a) ∈ s → G.encodeStar hN tags v = a) → G.signOK M s := by
  obtain ⟨s,hs⟩ := G.component_signs M N π hM hN
  obtain ⟨u,hu,eq,_⟩ := G.realize_nets M N π (fun _ _ _ => False) small hs
    (fun _ => ⟨fun h => h,fun h => False.elim h,fun h => False.elim h⟩)
    (fun _ _ _ h => False.elim h)
  obtain ⟨tags,decode⟩ := G.label_signals hM hN hu
  have ee : G.decoded M (G.encodeStar hN tags) = u := by
    funext b v i
    exact decode b v i
  refine ⟨tags,?_,G.decoded_signOK hN tags (ee.symm ▸ hu)⟩
  rw [ee]
  refine ⟨hu, by rw [eq]; exact hs, ?_⟩
  intro R hR same colors
  rw [eq]
  exact G.realize_turns M N π R hM hN small hs hR same colors

end TriangleFree.Graph

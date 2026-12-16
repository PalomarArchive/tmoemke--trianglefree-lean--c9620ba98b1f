-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalBatch
public import TriangleFree.LocalMove

@[expose] public section

/-!
The exterior of a partial local expansion is characterized exactly by
the terminal exterior and the exposed prescriptions. All changes to
the score are constant in fibers of this refinement.
-/
namespace TriangleFree.Search.Position
open GateTrack

variable {m : ℕ} {S : Finset (Word m)} {F G K : Word m → ℝ}
    {f g : Word m → Word m} {t : GateTrack m} {a : Prices ℝ m}
    {A B : Word m} {π L J : Finset (GateKey m)}

def GateState (S : Finset (Word m)) (F : Word m → ℝ) (f : Word m → Word m)
    (π L : Finset (GateKey m)) (A : Word m) :=
  ∃ G g t a, LocalShape S G g t a ∧ t.Refs S G ∧ t.Live a ∧ MaxWord S G A ∧
    (∀ p ∈ π, p ∉ L → t.Has p) ∧ (∀ U V, g U = g V ↔ f U = f V ∧ GateSame L U V) ∧
    ∀ U V, g U = g V → G U - F U = G V - F V

theorem LocalShape.initial (shape : LocalShape S F f t a)
    (covered : ∀ p ∈ π, t.Has p) (pos : t.Live a) (refs : t.Refs S F)
    (top : MaxWord S F A) : GateState S F f π ∅ A := by
  refine ⟨_,_,_,_,shape,refs,pos,top,fun p hp _ => covered p hp,?_,?_⟩
  · intro U V
    simp [GateSame]
  exact fun _ _ _ => by simp

theorem transfer_max (top : MaxWord S F A) (other : MaxWord S F B)
    (peak : MaxWord S G A) (eq : G A - F A = G B - F B) : MaxWord S G B := by
  refine ⟨other.1,fun U hu => (peak.2 U hu).trans ?_⟩
  linarith [other.2 A top.1]

theorem GateState.keep (state : GateState S F f π L A) (top : MaxWord S F A)
    (other : MaxWord S F B) (exterior : f B = f A) (same : GateSame L A B) :
    GateState S F f π L B := by
  obtain ⟨G,g,u,b,shape,refs,pos,peak,covered,fixed,cost⟩ := state
  exact ⟨G,g,u,b,shape,refs,pos,transfer_max top other peak
    (cost _ _ ((fixed _ _).mpr ⟨exterior.symm,same⟩)),covered,fixed,cost⟩

theorem GateSame.both : GateSame (L ∪ J) A B ↔ GateSame L A B ∧ GateSame J A B := by
  constructor
  · intro h
    exact ⟨fun p hp => h _ (Finset.mem_union.mpr (.inl hp)),
      fun p hp => h _ (Finset.mem_union.mpr (.inr hp))⟩
  rintro ⟨l,r⟩ p hp
  exact (Finset.mem_union.mp hp).elim (l p) (r p)

theorem LocalShape.unseen (shape : LocalShape S G g t a)
    (fixed : ∀ U V, g U = g V ↔ f U = f V ∧ GateSame L U V) {p : GateKey m}
    (used : t.Has p) : p ∉ L := by
  obtain ⟨U,V,same,ne⟩ := shape.hidden used
  exact fun hp => ne (((fixed _ _).mp same).2 p hp).1

end TriangleFree.Search.Position

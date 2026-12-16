-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackParity

@[expose] public section

/-! A book gives each oriented edge two terminal locations, possibly
equal. Internal joins must preserve the terminal location. All edges
get a tag, including auxiliary partners and unused loops of zero net. -/
namespace TriangleFree.Forest.Model
open Graph Finset Wiring TurnPath Trails
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {e : Fin m}
    {M N : Word m} {B : Word (n+n)}

structure BookTrack (n m : ℕ) where
  f : Fin m → Fin (n+n)
  g : Fin m → Fin (n+n)
  step : Fin m → Fin m → Prop
  regular : Partial step
  join : ∀ i j, step i j → g i = f j

namespace BookTrack
variable (D : BookTrack n m)

noncomputable def index := tag D.step
noncomputable def src := beginAt D.step D.f
noncomputable def dst := endAt D.step D.f D.g
noncomputable def labels := univ.image D.index

def term (p : Fin (n+n)) (j : Fin m) : ℤ := below {p} {D.g j} - below {p} {D.f j}

theorem ends (A : Finset (Fin m)) (p : Fin (n+n)) :
    net D.src D.dst A {p} = ∑ j with D.index j ∈ A, D.term p j :=
  D.regular.net_tags D.f D.g D.join A {p}

theorem full (p : Fin (n+n)) :
    net D.src D.dst D.labels {p} = ∑ j, D.term p j := by
  rw [D.ends,filter_true_of_mem (by intro j hj; exact mem_image_of_mem _ hj)]

def Hubs (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (M N : Word m) : Prop :=
  ∀ v, trackHub G e v → ∀ j,
    |D.term (firstPort v) j| =
      (if M j ≠ N j then (P.trackLoad T e v (Graph.single j) : ℤ) else 0) ∧
    D.term (secondPort v) j = 0

def Outside (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (M N : Word m)
    (B : Word (n+n)) : Prop :=
  ∀ v, ¬ trackHub G e v → ∀ A : Finset (Fin m),
    ∃ W : Word 2, (∑ b, (W b).toNat) = P.trackTips T e v (blend M N D.index A) ∧
      ∀ b, ((W b).toNat : ZMod 2) - (B (trackPort v b)).toNat =
        ((net D.src D.dst A {trackPort v b} : ℤ) : ZMod 2)

/-- Every union of whole trails realizes the projected book parity and
both individual slots at every other vertex. This includes loops and
closed directed trails. No injectivity of chosen terminals is needed. -/
theorem realizes (l : P.Laws) (ref : P.Labels T e M B)
    (hub : D.Hubs P T e M N) (tip : D.Outside P T e M N B) (A : Finset (Fin m)) :
    ∃ W, P.Labels T e (blend M N D.index A) W ∧
      Realizes D.src D.dst A (ParitySites.project (projectAt G e) B)
        (ParitySites.project (projectAt G e) W) := by
  let Y := blend M N D.index A
  have one (v : Fin n) : ∃ W : Word 2, ¬ trackHub G e v →
      (∑ b, (W b).toNat) = P.trackTips T e v Y ∧
      ∀ b, ((W b).toNat : ZMod 2) - (B (trackPort v b)).toNat =
        ((net D.src D.dst A {trackPort v b} : ℤ) : ZMod 2) := by
    by_cases h : trackHub G e v
    · exact ⟨fun _ => false,fun bad => (bad h).elim⟩
    obtain ⟨w,hw⟩ := tip v h A
    exact ⟨w,fun _ => hw⟩
  choose L hL using one
  obtain ⟨W,hw,eq⟩ := track_labels L (fun v h => (hL v h).1)
  refine ⟨W,hw,?_⟩
  have away (v) (h : ¬ trackHub G e v) (b : Fin 2) :
      TriangleFree.Dual.parity {trackPort v b} (ParitySites.project (projectAt G e) W) -
        TriangleFree.Dual.parity {trackPort v b} (ParitySites.project (projectAt G e) B) =
        ((net D.src D.dst A {trackPort v b} : ℤ) : ZMod 2) := by
    rw [track_parity,track_parity,track_off W h,track_off B h,eq v h]
    exact (hL v h).2 b
  intro p
  refine Fin.addCases ?_ ?_ p
  · intro v
    by_cases h : trackHub G e v
    · rw [show Fin.castAdd n v = firstPort v from rfl,(hw.track_hub h).1,(ref.track_hub h).1,D.ends]
      exact P.trackLoad_delta T e v l M N _ (fun j => (hub v h j).1) D.index A
    exact away v h 0
  intro v
  by_cases h : trackHub G e v
  · rw [show Fin.natAdd n v = secondPort v from rfl,(hw.track_hub h).2,(ref.track_hub h).2,D.ends,
      sum_eq_zero (fun j _ => (hub v h j).2),Int.cast_zero,sub_zero]
  exact away v h 1

end BookTrack
end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalFresh
public import TriangleFree.PathGain
public import TriangleFree.LocalExchange

@[expose] public section

/-!
Choose the value of either child in a zero root fiber. A maximizing
lift may have any number of further exterior bonuses as long as
they have nonnegative combined gain against the chosen reference.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {m : ℕ} {S : Finset (Word m)} {K F h : Word m → ℝ}
    {g : Word m → Word m} {u : GateTrack m} {b : Prices ℝ m}
    {A : Word m} {s : ParitySite m} {a : ℝ}

theorem LocalShape.pick (shape : LocalShape S F g u b) (pos : 0 < a)
    (score : ∀ U, K U = F U + (h (s.project (g U)) + a * asScalar (s.project (g U) s.i)))
    (refs : ∀ c : Bool, ∃ U, MaxWord S K U ∧ s.project (g U) s.i = false ∧
      g U s.i = c ∧ Gain h (s.project (g U)))
    (top : MaxWord S K A) (off : s.project (g A) s.i = false)
    (j : Fin m) (child : j = s.i ∨ j = s.j) (r : Bool) :
    ∃ B, MaxWord S K B ∧ s.project (g B) = s.project (g A) ∧ g B j = r := by
  by_cases eq : g A j = r
  · exact ⟨A,top,rfl,eq⟩
  obtain ⟨Y,hy,hz,diff,gain⟩ := refs (!(g A s.i))
  obtain ⟨G,fiber,ex⟩ := shape.exchange
  let L := fun V => G V + (h (s.project V) + a * asScalar (s.project V s.i))
  have lift : FiberMax S K g L := by
    refine ⟨fun U hu => ?_,fun V hv => ?_⟩
    · rw [score]
      exact add_le_add_left (fiber.bound U hu) _
    obtain ⟨U,hu,rfl,e⟩ := fiber.attained V hv
    exact ⟨U,hu,rfl,by rw [score,e]⟩
  have good (U V) (flipEq : ∀ i, xor (U i) (V i) = xor (g A i) (g Y i)) :
      h (s.project (g A)) + h (s.project (g Y)) ≤ h (s.project U) + h (s.project V) :=
    gain _ _ _ (projected_xor s flipEq)
  have change := gate_flex_at (s := s) (h := h ∘ s.project) ex pos good
    (lift.tight top).1 (lift.tight hy).1 off hz (by simp [diff])
  obtain ⟨B,hB,e,_⟩ := lift.lift change
  refine ⟨B,hB,?_,?_⟩
  · rw [e]
    exact ParitySites.flip_at (L := [s]) (by simp) (by simp) _
  rw [e]
  simp only [flip,child,↓reduceIte]
  cases x : g A j <;> cases r <;> simp_all only [Bool.not_false,
    Bool.not_true]

end TriangleFree.Search.Position

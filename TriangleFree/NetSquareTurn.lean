-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetSquareBase

@[expose] public section

/-!
For a singleton fiber the stored net equals the incidence sign. Hence
two newly occupied positions in different singleton fibers inherit the
opposite signs of the simultaneous blue pairing.
-/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
variable {n m : ℕ} {G : Graph n m} {M N : DoubleWord n m} {C : Type*}
    [Fintype C] [DecidableEq C] {π : DLink n m → C} {z : Signals n m}

theorem Replay.single_pair (h : G.Replay π M N z) (x : DSite n) (i j : Fin (m+2))
    (ne : i ≠ j)
    (hi : G.slots M x.1 x.2 i = false) (hj : G.slots M x.1 x.2 j = false)
    (ni : G.slots N x.1 x.2 i = true) (nj : G.slots N x.1 x.2 j = true)
    (si : ∀ e, π e = π (linkAt x.1 x.2 i) → e = linkAt x.1 x.2 i)
    (sj : ∀ e, π e = π (linkAt x.1 x.2 j) → e = linkAt x.1 x.2 j) :
    z x.1 x.2 j = -z x.1 x.2 i := by
  have diff : π (linkAt x.1 x.2 i) ≠ π (linkAt x.1 x.2 j) :=
    fun e => ne (linkAt_injective x.1 x.2 (sj _ e))
  have eq := G.square_signs M N π h.nets x i j hi hj ni nj diff si sj
  rwa [single_net π z x j sj,single_net π z x i si] at eq

theorem Replay.single_star {M : Word m} {B : DoubleWord n m}
    (hb : G.DoubleFeasible B) (tags : Fin n → Fin 8 → Fin 3)
    (h : G.Replay π (G.double M) B (G.decoded (G.double M) (G.encodeStar hb tags)))
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s)
    (single : ∀ a i, G.newSingle M s a i → ∀ e, π e = π (.inl (false,i)) → e = .inl (false,i)) :
    G.squareOK M s := by
  intro x a ha i j ne hi hj
  rw [← r _ _ ha]
  have info (u : Fin m) (hu : G.newSingle M s a u) :
      G.slots (G.double M) false x (Fin.castAdd 2 u) = false ∧
      G.slots B false x (Fin.castAdd 2 u) = true ∧
      ∀ e, π e = π (linkAt false x (Fin.castAdd 2 u)) → e = linkAt false x (Fin.castAdd 2 u) := by
    refine ⟨?_,?_,?_⟩
    · simp [side,hu.1]
    · rw [← G.starSlots_encode hb tags x false,r _ _ ha,starSlots_ordinary]
      simpa using hu.2.1
    · simp only [linkAt,Fin.append_left]
      exact single a u hu
  obtain ⟨oi,ni,si⟩ := info i hi
  obtain ⟨oj,nj,sj⟩ := info j hj
  exact h.single_pair (false,x) (Fin.castAdd 2 i) (Fin.castAdd 2 j)
    (fun e => ne (Fin.ext (congrArg (fun p : Fin (m+2) => p.val) e))) oi oj ni nj si sj

end TriangleFree.Graph

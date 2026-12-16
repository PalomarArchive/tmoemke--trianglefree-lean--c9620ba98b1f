-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalFresh
public import TriangleFree.LocalMotion

@[expose] public section

/-!
Select a vanishing fee in a nonempty forest of exposed sites. If
possible, start the motion at a root whose bit is zero in the fixed
word. Among all roots that vanish, at most one has that bit zero.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Restore
open scoped Classical

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ}
    {f : Word m → Word m} {t : GateTrack m} {a : Prices ℝ m} {A : Word m}

theorem LocalShape.move_zero (shape : LocalShape S F f t a) (refs : t.Refs S F) (live : t.Live a)
    (flex : ∀ F a, LocalShape S F f t a → t.Refs S F → t.Live a → t.Flex S F f)
    (top : MaxWord S F A) (someRoot : ∃ i, t.atSlot i) :
    ∃ K b, LocalShape S K f t b ∧ t.Refs S K ∧ MaxWord S K A ∧
      (∀ U V, f U = f V → K U - F U = K V - F V) ∧ (∀ i, t.atSlot i → 0 ≤ b i) ∧
      (∃ i, t.atSlot i ∧ b i = 0) ∧ ∀ i j, t.atSlot i → t.atSlot j → b i = 0 → b j = 0 →
        f A i = false → f A j = false → i = j := by
  let R := Finset.univ.filter t.atSlot
  have roots (i) : i ∈ R ↔ t.atSlot i := by simp [R]
  have first : ∃ u ∈ R, f A u = true → ∀ i ∈ R, f A i = true := by
    by_cases h : ∀ i ∈ R, f A i = true
    · obtain ⟨i,hi⟩ := someRoot
      exact ⟨i,(roots i).mpr hi,fun _ => h⟩
    push Not at h
    obtain ⟨u,hu,off⟩ := h
    exact ⟨u,hu,fun e => (off e).elim⟩
  obtain ⟨u,hu,order⟩ := first
  let r : Roots m := ⟨S.image f,f A,R,u,hu,order⟩
  obtain ⟨G,hf,ex⟩ := shape.exchange
  have good : r.Good G := by
    refine ⟨ex,(hf.tight top).1,fun i hi => ?_⟩
    obtain ⟨p,z,hit⟩ := (roots i).mp hi
    obtain ⟨U,hU,hz,_⟩ := refs i p z hit false
    exact ⟨f U,(hf.tight hU).1,shape.zero hit U hz⟩
  obtain ⟨H,b,path,_,nonneg,⟨j,hj,zero⟩,only⟩ :=
    r.expose good (fun i hi => live i ((roots i).mp hi))
  obtain ⟨K,next,kept,best,change⟩ := shape.route refs live flex roots rfl rfl top hf good path
  exact ⟨K,b,next,kept,best,change,fun i hi => nonneg i ((roots i).mpr hi),
    ⟨j,(roots j).mp hj,zero⟩,fun i k hi hk zi zk ei ek =>
      (only i ((roots i).mpr hi) zi ei).trans (only k ((roots k).mpr hk) zk ek).symm⟩

end TriangleFree.Search.Position

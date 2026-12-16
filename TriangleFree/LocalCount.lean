-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalFresh
public import TriangleFree.LocalAux
public import TriangleFree.DecodeTrack

@[expose] public section

/-!
The names used in a real gate form a small subset of the function
space of possible names. Every projection erases one available
output coordinate and creates one genuinely new path name.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack
open scoped Classical

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ}
    {f : Word m → Word m} {t : GateTrack m} {a : Prices ℝ m}

noncomputable def GateTrack.outputs (f : Word m → Word m) :=
  Finset.univ.filter fun i => ∃ U, f U i = true

theorem GateTrack.mem_outputs {i : Fin m} :
    i ∈ outputs f ↔ ∃ U, f U i = true := by simp [outputs]

private theorem LocalShape.output_left (shape : LocalShape S F f t a)
    {s : ParitySite m} (free : Free f s) :
    s.i ∈ outputs (s.project ∘ f) := by
  obtain ⟨U,_⟩ := free.1
  obtain ⟨V,hv⟩ := shape.toggle s.i free.1 U
  rw [mem_outputs]
  by_cases on : s.project (f U) s.i = true
  · exact ⟨U,on⟩
  refine ⟨V,?_⟩
  rw [Function.comp_apply,s.mark,hv]
  rw [s.mark] at on
  simp only [flip,eq_self,or_self,s.distinct.symm,↓reduceIte]
  exact (by decide : ∀ a b c : Bool, xor a (xor b c) ≠ true →
    xor a (xor (!b) c) = true) _ _ _ on

theorem LocalShape.outputs_push (shape : LocalShape S F f t a)
    {s : ParitySite m} (free : Free f s) :
    outputs (s.project ∘ f) = (outputs f).erase s.j := by
  ext i
  rw [Finset.mem_erase]
  by_cases right : i = s.j
  · subst i
    simp [mem_outputs,s.erased]
  by_cases left : i = s.i
  · subst i
    exact iff_of_true (shape.output_left free) ⟨s.distinct,mem_outputs.mpr free.1⟩
  simp [mem_outputs,right,s.outside _ left right]

theorem LocalShape.keys_push (s : ParitySite m) :
    (t.push s (key f s)).keys = insert (key f s) t.keys := by
  ext p
  rw [mem_keys,push_has,Finset.mem_insert,mem_keys]

theorem LocalShape.count_keys (shape : LocalShape S F f t a) :
    t.keys.card + (outputs f).card = m := by
  induction shape with
  | start identity _ _ =>
    rw [identity]
    have no : (GateTrack.empty m).keys = ∅ := by
      ext k
      simp [mem_keys,Has,GateTrack.empty]
    have all : outputs (id : Word m → Word m) = Finset.univ := by
      ext i
      exact iff_of_true (mem_outputs.mpr ⟨fun _ => true,rfl⟩) (Finset.mem_univ _)
    simp [no,all]
  | move _ _ _ _ ih => exact ih
  | @push F f t a s b prev free _ _ _ ih =>
    have fresh : key f s ∉ t.keys := mt mem_keys.mp (prev.fresh s)
    have mem : s.j ∈ outputs f := mem_outputs.mpr free.2
    have pos := Finset.card_pos.mpr (show (outputs f).Nonempty from ⟨_,mem⟩)
    rw [keys_push,Finset.card_insert_of_notMem fresh,prev.outputs_push free,
      Finset.card_erase_of_mem mem]
    omega

theorem LocalShape.keys_le (shape : LocalShape S F f t a) : t.keys.card ≤ m :=
  (Nat.le_add_right _ _).trans_eq shape.count_keys

variable {n : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {Z : Position W D K} {u : Fin n → GateTrack m}

theorem Tracked.keys_le (track : Z.Tracked u) (v) : (u v).keys.card ≤ m := by
  obtain ⟨_,shape,_⟩ := track.locally v
  exact shape.keys_le

theorem Tracked.count_keys (track : Z.Tracked u) : (∑ v, (u v).keys.card) ≤ n*m := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => track.keys_le v)

end TriangleFree.Search.Position

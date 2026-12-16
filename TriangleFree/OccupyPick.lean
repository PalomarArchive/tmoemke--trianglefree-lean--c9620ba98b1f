-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupySmall
public import TriangleFree.OccupySelect

@[expose] public section

/-! A group supplying the requested decrease either carries no tag,
or meets the occupancy table once. In the latter case the parity
exchange determines a second group. All other changes then take
place in groups having two tags and no remaining degree shift. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n m l : ℕ} {ι β : Type} [Fintype ι] {G : Graph n m} {P : Model G β}
  {x y : Word m × β} {r s : Vec n} {v : Fin n} {X Y : Word l}
  {S : Finset (Word l)} {F : Word l → ℚ} {d : ι → Vec n} {tag : ι → Finset (Fin l)}
  {c : ι → ℚ}

theorem Groups.pick (h : Groups r s X Y d tag) (o : Decode P r s x y S F X Y d tag c)
    (ex : Exchange S F) (hx : X ∈ S) (hy : Y ∈ S) (lt : s v < r v) :
    ∃ z, Step z ∧ z v < 0 ∧ Fits z (s-r) ∧ (Pairable r → Pairable s → EvenStep z) ∧
      P.Output x y r s (r+z) (s-z) := by
  classical
  obtain ⟨j,neg⟩ := h.negative lt
  have sm := (h.short j).off neg.ne
  rcases (show (tag j).card = 0 ∨ (tag j).card = 1 by omega) with none|one
  · have unchanged : Changed tag X Y X Y {j} {j} := by
      refine ⟨fun _ _ => ⟨rfl,rfl⟩,fun i a ha => ?_⟩
      have ne : i ≠ j := by
        rintro rfl
        simp [card_eq_zero.mp none] at ha
      simp [ne]
    have out := o {j} {j} X Y hx hy unchanged (by linarith) (fun _ _ _ _ => Iff.rfl) rfl
    refine ⟨d j,?_,neg,?_,fun a b => ?_,?_⟩
    · simpa [Short,Step,none] using h.short j
    · simpa using h.fits {j}
    · simpa [Balanced,EvenStep,none] using h.even a b j
    · simpa using out
  obtain ⟨k,D,E,A,C,ne,two,ha,hc,same,single,changes,pay⟩ :=
    select ex hx hy h.cover h.sep (fun u => (h.short u).bound) one c
  have left := h.reduce ne (D := D) fun i g => (single i g).1
  have right := h.reduce ne (D := E) fun i g => (single i g).2
  have deleted : MatchAt r s d D E := by
    intro w _ u hu
    obtain ⟨p,q⟩ := single u ((h.short u).off hu)
    exact p.trans q.symm
  have out := o D E A C ha hc ⟨same,changes⟩ pay deleted (left.trans right.symm)
  rw [left,right] at out
  obtain ⟨a,b,f,e⟩ := h.two one two ne lt neg
  exact ⟨_,a,b,f,e,out⟩

end TriangleFree.Forest.Tag

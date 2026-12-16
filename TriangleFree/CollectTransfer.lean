-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectBase

@[expose] public section

namespace TriangleFree.Forest.Tag
open Finset Graph
variable {n : ℕ} {α : Type} {D : α → Prop} {cnt : α → Fin n → ℕ} {val : α → ℚ}

theorem Realizes.transfer (r : Realizes D cnt val) {γ : Type}
    {D' : γ → Prop} {cnt' : γ → Fin n → ℕ} {val' : γ → ℚ}
    (source : ∀ a, D' a → ∃ b, D b ∧ cnt' a = cnt b ∧ val' a ≤ val b)
    (target : ∀ b, D b → ∃ a, D' a ∧ cnt' a = cnt b ∧ val b ≤ val' a) :
    Realizes D' cnt' val' := by
  obtain ⟨l,⟨t⟩⟩ := r
  refine ⟨l,⟨⟨t.loc,t.S,t.F,t.exchange,?_,?_⟩⟩⟩
  · intro a ha
    obtain ⟨b,hb,ab,le⟩ := source _ ha
    obtain ⟨x,hx,bx,le'⟩ := t.read _ hb
    exact ⟨x,hx,ab.trans bx,le.trans le'⟩
  · intro x hx
    obtain ⟨b,hb,bx,le⟩ := t.write _ hx
    obtain ⟨a,ha,ab,le'⟩ := target _ hb
    exact ⟨a,ha,ab.trans bx,le.trans le'⟩

theorem Realizes.encoding (r : Realizes D cnt val) (O : Occupancy n {a // D a})
    (loads : ∀ a i, O.load a i = (cnt a.val i : ℚ)) (scores : ∀ a, O.score a = val a.val) :
    ∃ l, Nonempty (Encoding O l) := by
  obtain ⟨l,⟨t⟩⟩ := r
  have eq (a : {a // D a}) (X) (h : cnt a.val = units t.loc X) :
      O.load a = load t.loc X :=
    funext fun i => by rw [loads,h,units_cast]
  obtain ⟨a,h0,_⟩ := O.empty
  obtain ⟨Z,hz,sz,_⟩ := t.read _ a.property
  have zero : Z = fun _ => false := by
    funext i
    have low : (if t.loc i = t.loc i then (Z i).toNat else 0) ≤ units t.loc Z (t.loc i) :=
      single_le_sum (f := fun j => if t.loc j = t.loc i then (Z j).toNat else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h := h0 (t.loc i)
    rw [loads,sz,Nat.cast_eq_zero] at h
    rw [h] at low
    cases hi : Z i <;> simp [hi] at low ⊢
  refine ⟨l,⟨⟨t.loc,t.S,t.F,t.exchange,fun _ hx =>
    load_even_of_exchange t.loc t.exchange (zero ▸ hz) hx,?_,?_⟩⟩⟩
  · intro b
    obtain ⟨X,hx,h,le⟩ := t.read _ b.property
    exact ⟨X,hx,eq b X h,by rw [scores]; exact le⟩
  intro X hx
  obtain ⟨b,hb,h,le⟩ := t.write _ hx
  exact ⟨⟨b,hb⟩,eq ⟨b,hb⟩ X h,by rw [scores]; exact le⟩

end TriangleFree.Forest.Tag

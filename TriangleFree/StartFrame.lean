-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Seed
public import TriangleFree.Preserved
public import TriangleFree.Frame

@[expose] public section

/-!
Initially every original bit has its singleton test. At a later
frame the singleton condition on the live marks of a center gives
the corresponding condition on its original row.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual TriangleFree.CycleOdd.Trace

variable {n m : ℕ}

def startFrame (W : Wires n m) : Frame W ∅ (blank W) (fun _ => id) where
  A := allTests n m
  hist := by
    apply History.start
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p.2,rfl,rfl⟩
  size := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p.2,Finset.mem_singleton_self _⟩
  lab := primitive
  mem p _ := Finset.mem_image_of_mem _ (Finset.mem_univ p)
  gate _ _ := rfl
  inj _ _ _ _ h := primitive_injective h
  reads p _ X := read_primitive (fun _ => X) p
  paired Y agree p := by
    rw [read_primitive,read_primitive]
    change reading Y p = reading Y (W.rev p)
    simp only [reading,agree p]
  old := by simp [blank]

theorem preserved_start (W : Wires n m) : Preserved W (blank W) (fun _ => id) :=
  fun _ _ => ⟨rfl,fun _ => rfl⟩

variable {W : Wires n m} {H : Family n m} {L : Layout (Port n m)} {f : MapAt n m}

theorem Frame.live_one (E : Frame W H L f) {Y : Assignment n m}
    {g : Finset (Port n m)} (hg : g ∈ L.groups)
    (one : ∃! p, p ∈ g ∧ f p.1 (Y p.1) p.2 = true) :
    ∃ t ∈ g.image E.lab, readTest Y t = 1 ∧
      ∀ u ∈ g.image E.lab, u ≠ t → readTest Y u = 0 := by
  have eq (p) (hp : p ∈ g) :
      readTest Y (E.lab p) = if f p.1 (Y p.1) p.2 then 1 else 0 := by
    have live := L.live_mark hg hp
    rw [readTest,E.gate p live,E.reads p live]
  obtain ⟨p,⟨hp,bit⟩,uniq⟩ := one
  refine ⟨E.lab p,Finset.mem_image_of_mem _ hp,by rw [eq p hp,ite_eq_left bit],?_⟩
  intro u hu ne
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
  rw [eq q hq,ite_eq_right (fun h => ne (congrArg E.lab (uniq q ⟨hq,h⟩)))]

end TriangleFree.Search.Layout

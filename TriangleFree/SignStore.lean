-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignComponents

@[expose] public section

/-!
For any edge partition, put the net sign on the first occupied position
of its component at a vertex. The common local encoding recovers all
component totals, even when the partition has arbitrarily many parts.
-/
namespace TriangleFree.Graph
open Signs Finset

variable {n m : ℕ} {C : Type*} [DecidableEq C] (G : Graph n m)
    (M N : DoubleWord n m) (π : DLink n m → C)

def componentPlaces (x : DSite n) (c : C) : Finset (Fin (m + 2)) :=
  univ.filter fun i => π (linkAt x.1 x.2 i) = c ∧
    (G.slots M x.1 x.2 i = true ∨ G.slots N x.1 x.2 i = true)

theorem component_zero (x : DSite n) (c : C) (empty : ¬ (G.componentPlaces M N π x c).Nonempty) :
    G.componentDegree M N π c x = 0 := by
  rcases x with ⟨b,v⟩
  rw [componentDegree,sum_filter,sum_links _ b v (fun _ _ h => by simp [linkDegree,h])
    (fun _ _ h => by simp [linkDegree,h])]
  apply sum_eq_zero
  intro i _
  split
  next hc =>
    have absent : ¬(G.slots M b v i = true ∨ G.slots N b v i = true) :=
      fun h => empty ⟨i,mem_filter.mpr ⟨mem_univ _,hc,h⟩⟩
    simp at absent
    simp only [G.ld_at,multiplicity,absent.1,absent.2]
    rfl
  · rfl

def mark (s : C → DSite n → ℤ) (x : DSite n) (c : C) (i : Fin (m + 2)) : ℤ :=
  if h : (G.componentPlaces M N π x c).Nonempty then
    if (G.componentPlaces M N π x c).min' h = i then s c x else 0
  else 0

def storeNet (s : C → DSite n → ℤ) : Signals n m :=
  fun b v i => G.mark M N π s (b,v) (π (linkAt b v i)) i

theorem mark_present (s : C → DSite n → ℤ) (x : DSite n) (c : C) (i : Fin (m + 2))
    (nz : G.mark M N π s x c i ≠ 0) : i ∈ G.componentPlaces M N π x c ∧
      G.mark M N π s x c i = s c x := by
  unfold mark at nz ⊢
  split
  next h =>
    split
    next hi => exact ⟨hi ▸ min'_mem _ h,rfl⟩
    next hi => simp [h,hi] at nz
  next h => simp [h] at nz

variable [Fintype C] {s : C → DSite n → ℤ}

theorem store_label (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N)
    (hs : Labeling (G.componentDegree M N π) (G.bluePair N π) s) :
    ∃ tags, ∀ b v i, G.readSign M v (G.encodeStar hN tags v) b i = G.storeNet M N π s b v i := by
  refine G.label_support hM hN _ ?_ ?_
  · intro b v i
    by_cases hz : G.storeNet M N π s b v i = 0
    · exact Or.inl hz
    have e := (G.mark_present M N π s (b,v) (π (linkAt b v i)) i hz).2
    have h : Odd (G.componentDegree M N π (π (linkAt b v i)) (b,v)) := by
      by_contra hn
      exact hz (e.trans (hs.off _ _ hn))
    rw [storeNet,e]
    exact Or.inr (hs.active _ _ h)
  · intro b v i hm hn
    by_contra nz
    have inc := (G.mark_present M N π s (b,v) (π (linkAt b v i)) i nz).1
    have occ := (mem_filter.mp inc).2.2
    simp [hm,hn] at occ

theorem net_recovered (hs : Labeling (G.componentDegree M N π) (G.bluePair N π) s)
    (x : DSite n) (c : C) :
    ∑ i with π (linkAt x.1 x.2 i) = c, G.storeNet M N π s x.1 x.2 i = s c x := by
  have eq : ∑ i with π (linkAt x.1 x.2 i) = c, G.storeNet M N π s x.1 x.2 i =
      ∑ i, G.mark M N π s x c i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    next h => rw [storeNet,h]
    next h =>
      by_contra hn
      exact h (mem_filter.mp (G.mark_present M N π s x c i (Ne.symm hn)).1).2.1
  rw [eq]
  by_cases h : (G.componentPlaces M N π x c).Nonempty
  · simp only [mark,h,dite_true,sum_ite_eq,mem_univ,ite_true]
  · have off := hs.off c x (by rw [G.component_zero M N π x c h]; decide)
    simp [mark,h,off]

theorem component_labels (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N) :
    ∃ tags s, Labeling (G.componentDegree M N π) (G.bluePair N π) s ∧
      (∀ b v i, G.readSign M v (G.encodeStar hN tags v) b i = G.storeNet M N π s b v i) ∧
      ∀ x : DSite n, ∀ c, ∑ i with π (linkAt x.1 x.2 i) = c,
        G.readSign M x.2 (G.encodeStar hN tags x.2) x.1 i = s c x := by
  obtain ⟨z,hz⟩ := G.component_signs M N π hM hN
  obtain ⟨tags,decode⟩ := G.store_label M N π hM hN hz
  refine ⟨tags,z,hz,decode,?_⟩
  intro x c
  simp only [decode]
  exact G.net_recovered M N π hz x c

end TriangleFree.Graph

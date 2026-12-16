-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCross

@[expose] public section

/-! Local accounting for one part of a physical star. Internal turns
cancel in both totals. Only the bits at slots used by exits are needed. -/
namespace TriangleFree.Wiring.LocalTurn
open Finset
variable {r q : ℕ} {X Y : Word r} {z : Fin r → ℤ} {f : Fin r → Fin r}
    {W : Word q} {u : Vec q} {g : Finset (Fin r)} {s : Finset (Fin q)}
    (h : LocalTurn X Y z f)

/-- A block of physical pins realizes both totals for its logical group. -/
structure Physical (X Y : Word r) (z : Fin r → ℤ) (W : Word q) (u : Vec q)
    (g : Finset (Fin r)) (s : Finset (Fin q)) : Prop where
  total : ∑ j ∈ s, u j = ∑ i ∈ g, (z i : ℚ)
  unit : ∀ j ∈ s, u j ≠ 0 → |u j| = 1
  changes : ∑ j ∈ s, sign W j * |u j| = ∑ i ∈ g, diff X Y i

include h in
theorem physical_single {i : Fin r} {j : Fin q} (old : W j = X i) (signal : u j = z i) :
    Physical X Y z W u {i} {j} := by
  constructor
  · simpa only [sum_singleton] using signal
  · intro j' hj ne
    obtain rfl := mem_singleton.mp hj
    have ch : X i ≠ Y i := fun e => ne (by rw [signal,h.off i e,Int.cast_zero])
    rcases h.active i ch with e|e <;> simp [signal,e]
  rw [sum_singleton,sum_singleton,signal,sign,old]
  by_cases ch : X i = Y i
  · simp [h.off i ch,diff,ch]
  rcases h.active i ch with e|e <;> cases a : X i <;> cases b : Y i <;>
    simp [e,diff,bit,a,b] at ch ⊢

include h in
theorem physical_inactive (off : ∀ i ∈ g, X i = Y i) (zero : ∀ j ∈ s, u j = 0) :
    Physical X Y z W u g s := by
  constructor
  · rw [sum_eq_zero zero,sum_eq_zero (fun i hi => by rw [h.off i (off i hi),Int.cast_zero])]
  · exact fun j hj ne => (ne (zero j hj)).elim
  rw [sum_eq_zero (fun j hj => by rw [zero j hj,abs_zero,mul_zero]),
    sum_eq_zero (fun i hi => (diff_zero_iff X Y i).mpr (off i hi))]

include h in
theorem sum_exits (g : Finset (Fin r)) :
    (∑ i ∈ g, (z i : ℚ)) = ∑ i ∈ exits X Y f g, (z i : ℚ) :=
  h.reduce g _ (by intro i e; simp [h.off i e])
    (by intro i _ ne _; simp [(h.turn i ne).2.2.2])

include h in
theorem diff_exits (g : Finset (Fin r)) :
    (∑ i ∈ g, diff X Y i) = ∑ i ∈ exits X Y f g, diff X Y i :=
  h.reduce g _ (fun i e => (diff_zero_iff X Y i).mpr e) (by
    intro i _ ne _
    obtain ⟨a,b,_⟩ := h.turn i ne
    rw [diff,diff,a,b,neg_sub])

/- An injective assignment of exits suffices even if the group has
extra dormant ports. No count assumption is needed on these ports. -/
include h in
theorem physical_exits (p : Fin r → Fin q) (inj : Set.InjOn p (exits X Y f g))
    (sub : ∀ i ∈ exits X Y f g, p i ∈ s)
    (old : ∀ i ∈ exits X Y f g, W (p i) = X i)
    (signal : ∀ i ∈ exits X Y f g, u (p i) = z i)
    (zero : ∀ j ∈ s, j ∉ (exits X Y f g).image p → u j = 0) :
    Physical X Y z W u g s := by
  have inside : (exits X Y f g).image p ⊆ s := image_subset_iff.mpr sub
  constructor
  · rw [← sum_subset inside (fun j hj out => zero j hj out),sum_image inj,h.sum_exits g]
    exact sum_congr rfl signal
  · intro j hj ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (of_not_not fun out => ne (zero j hj out))
    exact (h.physical_single (old i hi) (signal i hi)).unit _ (mem_singleton_self _) ne
  rw [← sum_subset inside (fun j hj out => by rw [zero j hj out,abs_zero,mul_zero]),
    sum_image inj,h.diff_exits g]
  refine sum_congr rfl fun i hi => ?_
  simpa only [sum_singleton] using (h.physical_single (old i hi) (signal i hi)).changes

include h in
theorem physical_placed {A : Word 2} (P : Placement X Y f g A)
    (p : Fin 2 → Fin q) (inj : Function.Injective p)
    (old : ∀ j, W (p j) = A j) (signal : ∀ j, u (p j) = P.signal z j) :
    Physical X Y z W u g (univ.image p) := by
  refine h.physical_exits (p ∘ P.slot) (fun _ hi _ hj e => P.inj hi hj (inj e))
    (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun i hi => (old _).trans (P.bit_eq i hi))
    (fun _ hi => (signal _).trans (P.at_slot hi)) ?_
  intro j hj out
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  rw [signal,Placement.signal]
  exact sum_eq_zero fun i hi => ite_eq_right fun e =>
    out (mem_image.mpr ⟨i,hi,congrArg p e⟩)

end TriangleFree.Wiring.LocalTurn

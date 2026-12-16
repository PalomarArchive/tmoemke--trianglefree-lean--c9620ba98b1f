-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBitsBase
public import TriangleFree.Complement

@[expose] public section

/-! A binary exchange table containing the zero word supplies an occupancy
with even total load, also when several bits occupy the same vertex. -/

namespace TriangleFree.Forest.Tag
open Finset Graph
variable {n l : ℕ}

theorem load_weight (f : Fin l → Fin n) (X : Word l) :
    (∑ v, load f X v) = (dist (fun _ => false) X : ℚ) := by
  unfold load dist
  rw [sum_comm,Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul,slot_sum]
  cases X a <;> simp [bit]

theorem load_even_of_exchange {S : Finset (Word l)} {F : Word l → ℚ} {X : Word l}
    (f : Fin l → Fin n) (ex : Exchange S F) (z : (fun _ => false : Word l) ∈ S)
    (hX : X ∈ S) : EvenStep (load f X) := by
  obtain ⟨k,hk⟩ := even_of_exchange ex _ z _ hX
  refine ⟨k,?_⟩
  rw [load_weight,hk,Nat.cast_add,Int.cast_natCast,two_mul]

def table (S : Finset (Word l)) (F : Word l → ℚ) (f : Fin l → Fin n)
    (z : (fun _ => false : Word l) ∈ S) (h : F (fun _ => false) = 0) :
    Occupancy n ↥S where
  load b := load f b.val
  score b := F b.val
  nonneg b v := by
    obtain ⟨k,hk⟩ := load_natural f b.val v
    exact hk.symm ▸ Nat.cast_nonneg k
  empty := ⟨⟨_,z⟩,fun v => by simp [load,bit],h⟩

def table_encoding (S : Finset (Word l)) (F : Word l → ℚ) (f : Fin l → Fin n)
    (z : (fun _ => false : Word l) ∈ S) (h : F (fun _ => false) = 0)
    (ex : Exchange S F) : Encoding (table S F f z h) l where
  loc := f
  S := S
  F := F
  exchange := ex
  even _ hX := load_even_of_exchange f ex z hX
  read b := ⟨b.val,b.property,rfl,le_rfl⟩
  write X hX := ⟨⟨X,hX⟩,rfl,le_rfl⟩

end TriangleFree.Forest.Tag

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePadPins

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual
open scoped Classical
variable {n : ℕ} (P : Panel n)

noncomputable def domain : Dual.Domain P.gates P.arity := fun v =>
  let i := P.index.symm v
  (P.cell i).S.image (pad (P.fits i))

noncomputable def table : Dual.Table P.gates P.arity ℚ := fun v Y =>
  let i := P.index.symm v
  (P.cell i).F (trim (P.fits i) Y)

noncomputable def encode (X : P.State) : Assignment P.gates P.arity := fun v =>
  let i := P.index.symm v
  pad (P.fits i) (X i)

noncomputable def decode (A : Assignment P.gates P.arity) : P.State := fun i =>
  trim (P.fits i) (A (P.index i))

theorem domain_index (i : P.I) :
    P.domain (P.index i) = (P.cell i).S.image (pad (P.fits i)) := by
  exact congrArg (fun k => (P.cell k).S.image (pad (P.fits k))) (P.index.symm_apply_apply i)

theorem table_index (i : P.I) (Y : Word P.arity) :
    P.table (P.index i) Y = (P.cell i).F (trim (P.fits i) Y) := by
  exact congrArg (fun k => (P.cell k).F (trim (P.fits k) Y)) (P.index.symm_apply_apply i)

theorem exchange (v : Fin P.gates) : Exchange (P.domain v) (P.table v) := by
  obtain ⟨i,rfl⟩ := P.index.surjective v
  rw [P.domain_index,funext (P.table_index i)]
  exact exchange_pad _ (P.cell i).ex

theorem encode_index (X : P.State) (i : P.I) :
    P.encode X (P.index i) = pad (P.fits i) (X i) := by
  exact congrArg (fun k => pad (P.fits k) (X k)) (P.index.symm_apply_apply i)

theorem encode_port (X : P.State) (p : P.Pin) :
    P.encode X (P.port p).1 (P.port p).2 = X p.1 p.2 := by
  simp only [port,encode_index,pad_on]

theorem decode_port (A : Assignment P.gates P.arity) (p : P.Pin) :
    P.decode A p.1 p.2 = A (P.port p).1 (P.port p).2 := rfl

theorem decode_encode (X : P.State) : P.decode (P.encode X) = X := by
  funext i
  rw [decode,encode_index,trim_pad]

theorem decode_mem {A : Assignment P.gates P.arity} (h : ∀ v, A v ∈ P.domain v)
    (i : P.I) : P.decode A i ∈ (P.cell i).S ∧ pad (P.fits i) (P.decode A i) = A (P.index i) := by
  have hi := h (P.index i)
  rw [domain_index] at hi
  obtain ⟨X,hX,e⟩ := mem_image.mp hi
  rw [decode,← e,trim_pad]
  exact ⟨hX,rfl⟩

theorem encode_decode {A : Assignment P.gates P.arity} (h : ∀ v, A v ∈ P.domain v) :
    P.encode (P.decode A) = A := by
  funext v
  obtain ⟨i,rfl⟩ := P.index.surjective v
  rw [encode_index]
  exact (P.decode_mem h i).2

theorem word_padding {i : P.I} {Y : Word P.arity} (h : Y ∈ P.domain (P.index i))
    {j : Fin P.arity} (hj : (P.cell i).width ≤ j.val) : Y j = false := by
  rw [domain_index] at h
  obtain ⟨X,_,rfl⟩ := mem_image.mp h
  exact pad_off _ _ _ hj

end TriangleFree.Wiring.Panel

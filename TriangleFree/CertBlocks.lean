-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertByOrder
public import TriangleFree.CertExtract

@[expose] public section

/-!
Transport of certified orders through permutations of tied blocks.
Every intermediate permutation has the same block membership. An
adjacent swap may therefore use the full maximal block at each step.
The argument allows arbitrarily many simultaneous ties.
-/
namespace TriangleFree.Search.HeightOrder

theorem blocks_of_adjacent {α : Type*} {h : α → ℝ} {ok : List α → Prop}
    (swap : ∀ (U B C V : List α) (a b : α) (H : ℝ),
      ok (U ++ (B ++ a :: b :: C) ++ V) → 0 < H → (∀ x ∈ U, H < h x) →
      (∀ x ∈ B ++ a :: b :: C, h x = H) → (∀ x ∈ V, h x < H) →
      ok (U ++ (B ++ b :: a :: C) ++ V)) (R : List α) : PositiveBlocks h ok R := by
  intro U A D V H hist sorted good ne pos high flat low perm
  suffices ∀ B, (∀ x ∈ B ++ A, h x = H) → ok (U ++ (B ++ A) ++ V) →
      ok (U ++ (B ++ D) ++ V) by
    simpa only [List.nil_append] using this [] (by simpa only [List.nil_append] using flat)
      (by simpa only [List.nil_append] using good)
  clear flat good hist sorted ne
  induction perm with
  | nil => exact fun _ _ src => src
  | cons a _ ih =>
    intro B flat src
    simpa only [List.append_assoc,List.singleton_append] using
      ih (B ++ [a]) (by simpa only [List.append_assoc,List.singleton_append] using flat)
        (by simpa only [List.append_assoc,List.singleton_append] using src)
  | swap => exact fun B flat src => swap U B _ V _ _ H src pos high flat low
  | trans first _ ih jh =>
    intro B flat src
    refine jh B (fun x hx => flat x ?_) (ih B flat src)
    exact ((List.Perm.refl B).append first).mem_iff.mpr hx

end TriangleFree.Search.HeightOrder

namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P : Position W D K}

theorem ByOrder.blocks
    (swap : ∀ (X : Position W D K) (f : Fin n → GateTrack m)
      (L : Fin n → List (ParitySite m)) (U B C V : List (Row n m))
      (a b : Row n m) (H : ℝ), X.PriceEndpoint f →
      P.cut.Chronicle X.cut L (U ++ (B ++ a :: b :: C) ++ V) → forestAt L = f →
      0 < H → (∀ x ∈ U, H < X.rowHeight x) →
      (∀ x ∈ B ++ a :: b :: C, X.rowHeight x = H) → (∀ x ∈ V, X.rowHeight x < H) →
      P.ByOrder X f (U ++ (B ++ b :: a :: C) ++ V)) :
    ∀ (X : Position W D K) f R, X.PriceEndpoint f →
      HeightOrder.PositiveBlocks X.rowHeight (P.ByOrder X f) R := by
  intro X f R point
  refine HeightOrder.blocks_of_adjacent ?_ R
  rintro U B C V a b H ⟨L,hist,e⟩
  exact swap X f L U B C V a b H point hist e

end TriangleFree.Search.Position

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReorderCut

@[expose] public section

/-!
For independent unabsorbed top sites the adjusted score has only a
linear payment on the post-block word. This specializes the argument
to equal positive site prices, with no incidence or height assumptions.
The exterior prices may differ arbitrarily and may be negative.
-/
namespace TriangleFree.ParitySites
open Dual.Reorder

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ} {X : Word m}
    {B R K : List (ParitySite m)} {q : Prices ℝ m}

theorem paid_prefix (pair : B.Pairwise ParitySite.Apart) (order : B.Perm (R ++ K))
    (top : MaxWord S (paidAt B F q) X) :
    MaxWord (S.image (project R)) (paidAt K (score R S F) q) (project R X) := by
  refine ⟨Finset.mem_image_of_mem _ top.1,fun U hu => ?_⟩
  obtain ⟨V,hv,rfl,eq⟩ := (fiber R S F).attained U hu
  have cmp := top.2 V hv
  simp only [paidAt,project_cut pair order,Function.comp_apply] at cmp
  rw [paidAt,paidAt,← eq]
  exact cmp.trans (add_le_add_left ((fiber R S F).bound X top.1) _)

end TriangleFree.ParitySites

namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual TriangleFree.Dual.Reorder TriangleFree.ParitySites

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {A W : Assignment n m}
    {L : Layout (Port n m)} (T : L.Round k) {c : Port n m → Bool}

theorem certified_top_order (gate : T.AtGates) (across : T.Across (directions A c))
    (base : accepts S W) (ex : ∀ v, Exchange (S v) (G v))
    (B : Fin n → List (ParitySite m)) (pair : ∀ v, (B v).Pairwise ParitySite.Apart)
    {M : Layout (Port n m)} {E : Finset (Finset (Port n m))}
    {D : Domain n m} {H : Table n m ℝ}
    (dom : ∀ v, D v = (S v).image (ParitySites.project (B v)))
    (fiber : ∀ v, FiberMax (S v) (G v) (ParitySites.project (B v)) (H v))
    (reg : M.FreeRegular D H E)
    (mark : ∀ v, ∀ t ∈ B v, ∃ g ∈ M.groups, g ∈ E ∧ (v,t.i) ∈ g)
    (q : Fin n → Prices ℝ m)
    (price : ∀ v, ∀ s ∈ B v, 0 < q v s.i ∧ ∀ t ∈ B v, q v t.i = q v s.i)
    (refs : ∀ v, ∀ s ∈ B v, ∃ X Y,
      MaxWord (S v) (paidAt (B v) (G v) (q v)) X ∧
      MaxWord (S v) (paidAt (B v) (G v) (q v)) Y ∧
      ParitySites.project (B v) X s.i = false ∧ ParitySites.project (B v) Y s.i = false ∧
      X s.i ≠ Y s.i)
    (R K : Fin n → List (ParitySite m)) (order : ∀ v, (B v).Perm (R v ++ K v))
    (sub : ∀ v, ∀ s ∈ T.sites A v, s ∈ K v) :
    T.Certified A (fun v => (S v).image (ParitySites.project (R v)))
      (fun v => ParitySites.score (R v) (S v) (G v)) c := by
  have post : accepts D (fun v => ParitySites.project (B v) (W v)) := by
    intro v
    rw [dom v]
    exact Finset.mem_image_of_mem _ (base v)
  refine T.certified_of_zeroPair gate across (W := fun v => ParitySites.project (R v) (W v)) ?_ ?_
  · exact fun v => Finset.mem_image_of_mem _ (base v)
  intro v s hs
  obtain ⟨_,rest,sep⟩ := List.pairwise_append.mp (pair_perm (pair v) (order v))
  have mem (t) (ht : t ∈ K v) := (order v).mem_iff.mpr (List.mem_append_right (R v) ht)
  have ks := sub v s hs
  have bs := mem s ks
  obtain ⟨X,Y,hx,hy,off,off',diff⟩ := refs v s bs
  have cut := project_cut (pair v) (order v)
  rw [cut,Function.comp_apply] at off off'
  have left (U : Word m) : ParitySites.project (R v) U s.i = U s.i :=
    ParitySites.outside (fun t ht =>
      ⟨(sep t ht s ks).1.symm,(sep t ht s ks).2.2.1.symm⟩) U
  have px := paid_prefix (pair v) (order v) hx
  have py := paid_prefix (pair v) (order v) hy
  have suffix := cut_fiber (pair v) (order v) (ParitySites.fiber (R v) (S v) (G v)) (fiber v)
  obtain ⟨pos,equal⟩ := price v s bs
  have free (t) (ht : t ∈ K v) (_ : s.i ≠ t.i) :
      ∀ U ∈ ((S v).image (ParitySites.project (R v))).image (ParitySites.project (K v)),
      flip U s.i t.i ∈ ((S v).image (ParitySites.project (R v))).image
        (ParitySites.project (K v)) → H v (flip U s.i t.i) ≠ H v U := by
    rw [Finset.image_image,← cut,← dom v]
    exact reg.no_flip post (mark v s bs) (mark v t (mem t ht))
  obtain ⟨turn,eq⟩ := top_pair rest ks (ParitySites.exchange (R v) (ex v)) suffix
    (fun t ht => equal t (mem t ht)) pos px py off off' (by rwa [left,left]) free
  refine ⟨_,px.1,?_,turn.2.1,eq⟩
  rw [proj,(ParitySites.simultaneous (T.sites_pairwise A v) _ _ hs).1]
  rwa [(ParitySites.simultaneous rest _ _ ks).1] at off

end TriangleFree.Search.Layout.Round

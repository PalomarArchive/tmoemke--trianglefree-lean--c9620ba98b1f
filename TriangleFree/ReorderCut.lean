-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReorderTop
public import TriangleFree.ReorderPermutation

@[expose] public section

/-!
Any reordered cut of a tied block. At a gate B lists all sites
of the block, R the prefix already projected, K the remaining sites.
All incidence bounds and both maximizing references are supplied
at the original gate. The parity bonuses may contain all later
ancestors. Only the common post-block table needs free regularity.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual TriangleFree.Dual.Reorder

variable {n m k d : ℕ} {S : Domain n m} {G : Table n m ℝ} {A : Assignment n m}
    {L : Layout (Port n m)} (T : L.Round k) {c : Port n m → Bool}

theorem certified_order (gate : T.AtGates) (across : T.Across (directions A c))
    (base : accepts S A) (ex : ∀ v, Exchange (S v) (G v))
    (B : Fin n → List (ParitySite m)) (pair : ∀ v, (B v).Pairwise ParitySite.Apart)
    {M : Layout (Port n m)} {E : Finset (Finset (Port n m))}
    {D : Domain n m} {H : Table n m ℝ}
    (dom : ∀ v, D v = (S v).image (ParitySites.project (B v)))
    (fiber : ∀ v, FiberMax (S v) (G v) (ParitySites.project (B v)) (H v))
    (reg : M.FreeRegular D H E)
    (mark : ∀ v, ∀ t ∈ B v, ∃ g ∈ M.groups, g ∈ E ∧ (v,t.i) ∈ g)
    (P : Fin n → Fin d → Finset (Fin m)) (b : Assignment n d) (a : Fin n → Prices ℝ d)
    (both : ∀ v, ∀ t ∈ B v, ∀ l, t.i ∈ P v l ↔ t.j ∈ P v l)
    (nonneg : ∀ v l, 0 ≤ a v l)
    (cap : ∀ v, ∀ s ∈ T.sites A v, ∀ i, height (P v) (a v) i ≤ height (P v) (a v) s.i)
    (top : ∀ v, ∀ s ∈ T.sites A v, ∀ i,
      height (P v) (a v) i = height (P v) (a v) s.i → ∃ t ∈ B v, i = t.i ∨ i = t.j)
    (refs : ∀ v, ∀ s ∈ T.sites A v, ∃ X Y,
      MaxWord (S v) (withFees (G v) (P v) (b v) (a v)) X ∧
      MaxWord (S v) (withFees (G v) (P v) (b v) (a v)) Y ∧
      Clear (P v) (b v) (a v) X s.i ∧ Clear (P v) (b v) (a v) Y s.i ∧
      s.project X s.i = false ∧ X s.i ≠ Y s.i)
    (R K : Fin n → List (ParitySite m)) (order : ∀ v, (B v).Perm (R v ++ K v))
    (sub : ∀ v, ∀ s ∈ T.sites A v, s ∈ K v) :
    T.Certified A (fun v => (S v).image (ParitySites.project (R v)))
      (fun v => ParitySites.score (R v) (S v) (G v)) c := by
  have post : accepts D (fun v => ParitySites.project (B v) (A v)) := by
    intro v
    rw [dom v]
    exact Finset.mem_image_of_mem _ (base v)
  refine T.certified_of_zeroPair gate across (W := fun v => ParitySites.project (R v) (A v)) ?_ ?_
  · exact fun v => Finset.mem_image_of_mem _ (base v)
  intro v s hs
  obtain ⟨X,Y,hx,hy,rx,ry,off,diff⟩ := refs v s hs
  have ks := (order v).mem_iff.mpr (List.mem_append_right _ (sub v s hs))
  have free (t) (ht : t ∈ B v) (_ : s.i ≠ t.i) :
      ∀ U ∈ (S v).image (ParitySites.project (B v)),
      flip U s.i t.i ∈ (S v).image (ParitySites.project (B v)) →
        H v (flip U s.i t.i) ≠ H v U := by
    rw [← dom v]
    exact reg.no_flip post (mark v s ks) (mark v t ht)
  obtain ⟨mem,left,right,turn,eq⟩ := permuted_pair (pair v) (ex v) (fiber v) (both v)
    (nonneg v) (cap v s hs) (top v s hs) hx hy rx ry diff free (order v) (sub v s hs)
  refine ⟨_,mem,?_,turn,eq⟩
  rw [proj,(ParitySites.simultaneous (T.sites_pairwise A v) _ _ hs).1,left,right]
  rwa [s.mark] at off

theorem certified_cut (gate : T.AtGates) (across : T.Across (directions A c))
    (base : accepts S A) (ex : ∀ v, Exchange (S v) (G v))
    (K : Fin n → List (ParitySite m)) (pair : ∀ v, (K v).Pairwise ParitySite.Apart)
    (sub : ∀ v, ∀ s ∈ T.sites A v, s ∈ K v)
    {M : Layout (Port n m)} {E : Finset (Finset (Port n m))}
    {D : Domain n m} {H : Table n m ℝ}
    (dom : ∀ v, D v = (S v).image (ParitySites.project (K v)))
    (fiber : ∀ v, FiberMax (S v) (G v) (ParitySites.project (K v)) (H v))
    (reg : M.FreeRegular D H E)
    (mark : ∀ v, ∀ t ∈ K v, ∃ g ∈ M.groups, g ∈ E ∧ (v,t.i) ∈ g)
    (P : Fin n → Fin d → Finset (Fin m)) (b : Assignment n d) (a : Fin n → Prices ℝ d)
    (both : ∀ v, ∀ t ∈ K v, ∀ l, t.i ∈ P v l ↔ t.j ∈ P v l)
    (nonneg : ∀ v l, 0 ≤ a v l)
    (cap : ∀ v, ∀ s ∈ T.sites A v, ∀ i, height (P v) (a v) i ≤ height (P v) (a v) s.i)
    (top : ∀ v, ∀ s ∈ T.sites A v, ∀ i,
      height (P v) (a v) i = height (P v) (a v) s.i → ∃ t ∈ K v, i = t.i ∨ i = t.j)
    (refs : ∀ v, ∀ s ∈ T.sites A v, ∃ X Y,
      MaxWord (S v) (withFees (G v) (P v) (b v) (a v)) X ∧
      MaxWord (S v) (withFees (G v) (P v) (b v) (a v)) Y ∧
      Clear (P v) (b v) (a v) X s.i ∧ Clear (P v) (b v) (a v) Y s.i ∧
      T.proj A v X s.i = false ∧ X s.i ≠ Y s.i) :
    T.Certified A S G c := by
  have local_refs : ∀ v, ∀ s ∈ T.sites A v, ∃ X Y,
      MaxWord (S v) (withFees (G v) (P v) (b v) (a v)) X ∧
      MaxWord (S v) (withFees (G v) (P v) (b v) (a v)) Y ∧
      Clear (P v) (b v) (a v) X s.i ∧ Clear (P v) (b v) (a v) Y s.i ∧
      s.project X s.i = false ∧ X s.i ≠ Y s.i := by
    intro v s hs
    obtain ⟨X,Y,hx,hy,rx,ry,off,diff⟩ := refs v s hs
    refine ⟨X,Y,hx,hy,rx,ry,?_,diff⟩
    rw [s.mark]
    rwa [proj,(ParitySites.simultaneous (T.sites_pairwise A v) _ _ hs).1] at off
  simpa only [ParitySites.score,ParitySites.project,Finset.image_id] using
    T.certified_order gate across base ex K pair dom fiber reg mark P b a both nonneg cap top
      local_refs (fun _ => []) K (fun _ => List.Perm.refl _) sub

end TriangleFree.Search.Layout.Round

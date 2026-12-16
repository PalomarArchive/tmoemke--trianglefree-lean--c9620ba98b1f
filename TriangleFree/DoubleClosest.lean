-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleGraph

@[expose] public section

/-! A nearest point in the fiber of an indecomposable projected endpoint
is indecomposable upstairs. This lets a local proof use both conditions
at once without invoking a theorem about faces. -/
namespace TriangleFree
variable {m d n r : ℕ}

theorem Split.after_left {M N U V : Word m} (sp : Split M N U V) (eq : U = M) : V = N := by
  subst U
  funext i
  exact ((diff_zero_iff V N i).mp (sub_eq_zero.mpr (add_left_cancel (sp i))))

theorem closest_indecomposable {S : Finset (Word m)} {T : Finset (Word d)}
    {A : Word d} {π : Fin m → Fin d} {N : Word m}
    (proj : ∀ X ∈ T, X ∘ π ∈ S) (lift : ∃ B ∈ T, B ∘ π = N)
    (hi : Indecomposable S (A ∘ π) N) :
    ∃ B ∈ T, B ∘ π = N ∧ Indecomposable T A B := by
  classical
  obtain ⟨X,hx,x⟩ := lift
  obtain ⟨B,hB,least⟩ := (T.filter fun B => B ∘ π = N).exists_min_image (dist A)
    ⟨X,Finset.mem_filter.mpr ⟨hx,x⟩⟩
  obtain ⟨hb,b⟩ := Finset.mem_filter.mp hB
  refine ⟨B,hb,b,?_⟩
  intro C hc D hd sp
  have split : Split (A ∘ π) N (C ∘ π) (D ∘ π) := by
    rw [← b]
    exact fun i => sp (π i)
  have size := split_dist sp
  rcases hi _ (proj C hc) _ (proj D hd) split with c|d
  · have := least D (Finset.mem_filter.mpr ⟨hd,split.after_left c⟩)
    exact Or.inl ((dist_zero_iff A C).mp (by omega)).symm
  · have rev : Split (A ∘ π) N (D ∘ π) (C ∘ π) := by
      intro i
      rw [split i, add_comm]
    have := least C (Finset.mem_filter.mpr ⟨hc,rev.after_left d⟩)
    exact Or.inr ((dist_zero_iff A D).mp (by omega)).symm

namespace Graph
open DoubleWord
variable (G : Graph n m)

theorem closest_double {M N : Word m} (hn : N ∈ G.family) (hi : Indecomposable G.family M N) :
    ∃ B ∈ G.doubleFamily, first B = N ∧ Indecomposable G.doubleFamily (G.double M) B := by
  apply closest_indecomposable (π := Fin.castAdd (m + (n + n)))
    (S := G.family) (T := G.doubleFamily) (A := G.double M) (N := N)
  · exact fun X hx => (G.double_projection _).mp ⟨X,hx,rfl⟩
  · exact (G.double_projection _).mpr hn
  · change Indecomposable G.family (first (G.double M)) N
    rwa [first_double]

theorem extends_of_both {M : Word m} {L : Lift m d r} (hm : G.Feasible M)
    (base : ∀ B ∈ G.doubleFamily, first B ≠ M →
      Indecomposable G.family M (first B) →
      Indecomposable G.doubleFamily (G.double M) B → L.Projects (diff M (first B))) :
    L.Extends G.family M := by
  refine ⟨m,G.family,M,id,(G.mem_family _).mpr hm,rfl,fun N hn => ⟨N,hn,rfl⟩,?_⟩
  intro N hn ne hi
  obtain ⟨B,hb,rfl,up⟩ := G.closest_double hn hi
  exact base B hb ne hi up

end Graph
end TriangleFree

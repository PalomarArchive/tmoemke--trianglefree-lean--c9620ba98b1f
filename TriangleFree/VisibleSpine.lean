-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleTwin
public import TriangleFree.VisibleRigid

@[expose] public section

namespace TriangleFree.Graph
open Visible

variable {n m : ℕ} (G : Graph n m) {M N : Word m} {x y : Fin n}

theorem transpose_hubs (a : G.Feasible M) (b : G.Feasible N)
    (d : Twins (G.paint M) (G.paint N) x y) :
    ∃ U, G.Feasible U ∧ G.degree U = G.degree M ∧
      ∀ i j, G.paint U i j = G.paint M (Equiv.swap x y i) (Equiv.swap x y j) := by
  let f := Equiv.swap x y
  let R (i j) := G.paint M (f i) (f j)
  have incl (i j) (h : R i j = true) : G.unionAdj M N i j := by
    by_contra neg
    simp only [unionAdj,not_or,Bool.not_eq_true] at neg
    have e := d.swaps (G.paint_good a) (G.paint_good b) i j
    unfold R f at h
    have z := bit_nonneg (G.paint N (f i) (f j))
    unfold f at z
    unfold load at e
    rw [neg.1,neg.2,h] at e
    norm_num [show bit true = 1 from rfl,show bit false = 0 from rfl] at e
    linarith
  have E := G.paint_draw (R := R) (fun i j => G.paint_symm M (f i) (f j)) incl
  have D : G.degree (G.draw R) = G.degree M := by
    rw [← G.paint_deg,E,← G.paint_deg M]
    funext i
    exact (Equiv.sum_comp f (fun j => bit (G.paint M (f i) j))).trans (d.fixed_degree i)
  refine ⟨G.draw R,G.feasible_of_safe _ ?_ ?_,D,by rw [E]; exact fun _ _ => rfl⟩
  · rw [D]; exact a.1
  · rw [E]
    exact fun i j k => G.paint_safe M a (f i) (f j) (f k)

theorem no_twins (a : G.Feasible M) (b : G.Feasible N) (rigid : G.Rigid M N)
    (d : Twins (G.paint M) (G.paint N) x y) : False := by
  obtain ⟨U,hu,du,pu⟩ := G.transpose_hubs a b d
  obtain ⟨V,hv,dv,pv⟩ := G.transpose_hubs b a d.flip
  have s : Split M N U V := by
    intro k
    rw [← G.paint_edge M k,← G.paint_edge N k,← G.paint_edge U k,
        ← G.paint_edge V k,pu,pv]
    exact (d.swaps (G.paint_good a) (G.paint_good b) _ _).symm
  have ne : G.paint M x y ≠ G.paint N x y := by
    intro e
    have l := d.edge
    rw [load,e] at l
    cases t : G.paint N x y <;> norm_num [t,bit] at l
  rcases rigid U V hu hv s du dv with e|e
  · subst U
    have eq : N = V := by
      funext i
      apply (diff_zero_iff N V i).mp
      have c := add_left_cancel (s i)
      simp [diff,c]
    subst V
    cases h : G.paint M x y
    · have h' : G.paint N x y = true := by
        cases k : G.paint N x y
        · exact (ne (h.trans k.symm)).elim
        · rfl
      exact d.flip.moves (G.paint_good b) h' pv
    · exact d.moves (G.paint_good a) h pu
  subst V
  have f := pv x y
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,G.paint_symm N] at f
  exact ne f

noncomputable def tips (M N : Word m) (x y : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun z => G.unionAdj M N x z ∧ G.unionAdj M N y z

theorem at_most_two (a : G.Feasible M) (b : G.Feasible N) (rigid : G.Rigid M N)
    (e : G.unionAdj M N x y) : (G.tips M N x y).card ≤ 2 := by
  classical
  let S := G.tips M N x y
  have mem (z) (h : z ∈ S) : G.unionAdj M N x z ∧ G.unionAdj M N y z :=
    (Finset.mem_filter.mp h).2
  have irr (i) : ¬ G.unionAdj M N i i := by simp [unionAdj,paint_irrefl]
  have nx : x ∉ S := fun h => irr x (mem x h).1
  have ny : y ∉ S := fun h => irr y (mem y h).2
  have f : G.unionAdj M N y x := by rw [unionAdj,G.paint_symm M,G.paint_symm N]; exact e
  have A := G.paint_good a
  have B := G.paint_good b
  have hitX (z) (h : z ∈ insert y S) : Union (G.paint M) (G.paint N) x z := by
    rcases Finset.mem_insert.mp h with rfl|g
    · exact e
    · exact (mem z g).1
  have hitY (z) (h : z ∈ insert x S) : Union (G.paint M) (G.paint N) y z := by
    rcases Finset.mem_insert.mp h with rfl|g
    · exact f
    · exact (mem z g).2
  change S.card ≤ 2
  by_contra h
  have c := (union_card A B x _ hitX).2
  rw [Finset.card_insert_of_notMem ny] at c
  obtain ⟨x₁,x₂,hx⟩ := saturated A B (by rw [Finset.card_insert_of_notMem ny]; omega) hitX
  obtain ⟨y₁,y₂,hy⟩ := saturated A B (by rw [Finset.card_insert_of_notMem nx]; omega) hitY
  apply G.no_twins a b rigid (x := x) (y := y)
  exact ⟨fun eq => irr y (eq ▸ e),⟨x₁,y₁⟩,⟨x₂,y₂⟩,by simp [hx],
    fun z zx zy => by simp [hx,hy,zx,zy]⟩

end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBonus
public import TriangleFree.CertReferences

@[expose] public section

/-!
Projected supports contain either both children of a site in the
initial disjoint block, or neither. A reference word for a path has
all its incident bonuses zero.
-/
namespace TriangleFree.Dual.Reorder
open TriangleFree.Search.Position.GateTrack (up Unlit)

variable {m : ℕ} {J : List (ParitySite m × ℝ)} {L : List (ParitySite m)}
    {i : Fin m} {X : Word m}

theorem clear_of_unlit (h : Unlit (J.map Prod.fst) i X) :
    Clear (columns J) (offsets J) (charges J) X i := by
  induction J generalizing i X with
  | nil => exact fun t => Fin.elim0 t
  | cons p J ih =>
    obtain ⟨s,r⟩ := p
    rw [List.map_cons,Unlit] at h
    intro t
    refine Fin.cases ?_ (fun u => ?_) t
    · intro hi _
      rw [siteBit_zero,h.1 ((columns_zero s r J i).mp hi)]
      rfl
    intro mem pos
    rw [siteBit_succ]
    exact ih h.2 u ((columns_succ s r J i u).mp mem) pos

theorem columns_both (pair : L.Pairwise ParitySite.Apart)
    (pre : L <+: J.map Prod.fst) (s : ParitySite m) (hs : s ∈ L) (t : Fin J.length) :
    s.i ∈ columns J t ↔ s.j ∈ columns J t := by
  induction J generalizing L with
  | nil => exact Fin.elim0 t
  | cons p J ih =>
    obtain ⟨u,r⟩ := p
    cases L with
    | nil => simp at hs
    | cons v L =>
      obtain ⟨R,hR⟩ := pre
      simp only [List.cons_append,List.map_cons,List.cons.injEq] at hR
      obtain ⟨rfl,hR⟩ := hR
      obtain ⟨sep,tail⟩ := List.pairwise_cons.mp pair
      rcases List.mem_cons.mp hs with eq | hs
      · subst v
        refine Fin.cases ?_ (fun a => ?_) t
        · simp [columns_zero]
        simp [columns_succ,up]
      obtain ⟨a,b,c,d⟩ := sep s hs
      refine Fin.cases ?_ (fun e => ?_) t
      · simp [columns_zero,a.symm,b.symm,c.symm,d.symm]
      rw [columns_succ,columns_succ,up,ite_eq_right (not_or.mpr ⟨a.symm,c.symm⟩),
        up,ite_eq_right (not_or.mpr ⟨b.symm,d.symm⟩)]
      exact ih tail ⟨R,hR⟩ hs e

end TriangleFree.Dual.Reorder

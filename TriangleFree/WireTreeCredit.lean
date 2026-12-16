-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreePrice

@[expose] public section

/-! Each nonzero book coefficient touches one of its two tree vertices.
A hub coefficient only touches the hub. No optimality hypothesis on the
word, and no coordinated routing of its chords, are involved. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e j : Fin m}

theorem bookLinear_zero (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (miss : ¬ ((G.edge j).1 ∈ ({(G.edge e).1,(G.edge e).2} : Finset (Fin n)) ∨
      (G.edge j).2 ∈ ({(G.edge e).1,(G.edge e).2} : Finset (Fin n)))) :
    P.bookLinear T own a b e (Graph.single j) = 0 := by
  have ne : e ≠ j := by rintro rfl; exact miss (.inl (mem_insert_self ..))
  have nofan (u : Fin n) (hu : u ∈ ({(G.edge e).1,(G.edge e).2} : Finset (Fin n))) :
      P.fan T (Graph.single j) e u = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    obtain ⟨_,w,_,v,f,g,F,sel⟩ := mem_fan.mp hk
    have eq : g = j := by simpa [Graph.single] using sel
    apply miss
    rw [← eq]
    rcases F.H with h|h
    · exact .inr (by simpa only [h] using hu)
    · exact .inl (by simpa only [h] using hu)
  have noRoute : P.routed T (Graph.single j) e = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    obtain ⟨ch,he⟩ := mem_routed.mp hk
    obtain ⟨_,w,u,v,p,f,g,F,_,_,sel⟩ := mem_chords.mp ch
    have eq : p = j := by simpa [Graph.single] using sel
    apply miss
    rw [← eq]
    simp only [F.eq,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact .inl (mem_insert_self ..)
    · rcases F.E with h|h <;> rcases F.F with k|k <;> simp [h,k]
    · rcases F.E with h|h <;> rcases F.H with k|k <;> simp [h,k]
  have noCharge : P.charged T (Graph.single j) (P.anchor T) e = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    obtain ⟨ch,pay⟩ := mem_charged.mp hk
    have routed : K ∈ P.routed T (Graph.single j) e :=
      mem_routed.mpr ⟨ch,pay ▸ (P.anchor_mem ch).2⟩
    simp [noRoute] at routed
  simp [bookLinear,oldSpokes,nofan _ (mem_insert_self ..),
    nofan _ (mem_insert_of_mem (mem_singleton_self _)),noRoute,noCharge,bit,Graph.single,ne]

theorem removedCoeff_local {v : P.BookIndex T} (ne : P.removedCoeff T own a b v j ≠ 0) :
    (G.edge j).1 ∈ P.bookSites T v ∨ (G.edge j).2 ∈ P.bookSites T v := by
  by_contra miss
  apply ne
  rcases v with e|i
  · exact P.bookLinear_zero T own a b miss
  simp only [bookSites,mem_singleton,not_or] at miss
  simp [removedCoeff,pieceLinear,hubLinear,occupied_cast,Graph.single,bit,mul_ite,
    incidence,miss.1,miss.2]

theorem HubPlan.removedCoeff_cover (_R : P.HubPlan S T a b d own) (_l : P.Laws)
    (_ev : P.EvenExchange) {v : P.BookIndex T} {j : Fin m}
    (ne : P.removedCoeff T own a b v j ≠ 0) :
    (G.edge j).1 ∈ P.bookSites T v ∨ (G.edge j).2 ∈ P.bookSites T v :=
  removedCoeff_local ne

end TriangleFree.Forest.Model

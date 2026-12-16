-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointSize

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

theorem hubTerm_chord (l : P.Laws) (same : ∀ t, H.edge t = G.edge (ι t))
    (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (he : e ∈ P.treeEdges T) (link : H.Links e i u) (spoke : H.Links j i v)
    (_hv : v ∈ T) (rt : (P.routed T (Graph.single j) e).Nonempty)
    (hu : u ∈ G.centers M (reported x) U V) :
    P.hubTerm T ι R x e i j = -R.signs x i false (Fin.castAdd 2 (ι j)) ∧
    P.hubTerm T ι R x e u j = R.signs x i false (Fin.castAdd 2 (ι j)) := by
  obtain ⟨K,hk⟩ := rt
  have ch := (mem_routed.mp hk).1
  obtain ⟨edge,on⟩ := P.chordOf_spec l ch
  have eq : P.chordOf T K = j := by simpa [Graph.single] using on
  have no (t) : P.fan T (Graph.single j) e t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun L hl => ?_
    apply P.chord_ne_spoke l ch hl
    rw [eq]
    exact Eq.symm (by simpa [Graph.single] using (P.spoke_removed he hl).2.1)
  have no' : e ≠ j := by rintro rfl; exact edge.not_tree l (eq.symm ▸ he)
  have one : P.routed T (Graph.single j) e = {K} := by
    ext L
    rw [mem_singleton]
    refine ⟨fun h => P.chord_inj l (mem_routed.mp h).1 ch ?_, by rintro rfl; exact hk⟩
    rw [eq]
    simpa [Graph.single] using (P.chordOf_spec l (mem_routed.mp h).1).2
  have hit : (H.edge j).1 = i ∨ (H.edge j).2 = i := by rcases spoke with h|h <;> simp [h]
  have away := ((joint_chord l he link hk).resolve_right (fun k => k.2 hit)).2
  rw [hubTerm_link link,hubTerm_link link.symm]
  simp [one,no,Graph.single,no',joint_zero (j := j) (R := R) same c ok hu (fun h => away h.1)]

theorem HubPlan.hubTerm_spoke (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (link : H.Links e i u) (spoke : H.Links j i v) (out : v ∉ T)
    (jmem : j ∈ P.bookSpokes T (fun _ => true) e) :
    P.hubTerm T ι R x e i j = -R.signs x i false (Fin.castAdd 2 (ι j)) ∧
    P.hubTerm T ι R x e u j = 0 := by
  obtain ⟨p,q,h,K,hk,eq⟩ := mem_bookSpokes.mp jmem
  have sel : K ∈ P.fan T (Graph.single j) e p := by
    rw [P.fan_mask]
    exact ⟨hk,by simp [Graph.single,eq]⟩
  have nope : j ∉ P.treeEdges T := eq.symm ▸ (P.spoke_removed he sel).2.2
  have no' : e ≠ j := by rintro rfl; exact nope he
  have pi : p = i := by
    obtain ⟨_,w,_,_,_,_,F,_⟩ := mem_fan.mp sel
    rw [F.spoke_id] at eq
    subst j
    rcases F.H.symm.cases_ends spoke with ⟨r,_⟩|⟨r,_⟩
    · exact r
    exact (out (r ▸ ((link_treeEdges h (mem_treeEdges.mp he).1).mp he).1)).elim
  subst p
  have uniq (t) (L : H.Page) (hl : L ∈ P.fan T (Graph.single j) e t) : t = i ∧ L = K :=
    (D.spoke_inj l ev he he hl sel (by rw [← eq]; simpa [Graph.single] using
      (P.spoke_removed he hl).2.1)).2
  have one : P.fan T (Graph.single j) e i = {K} := by
    ext L
    rw [mem_singleton]
    exact ⟨fun h => (uniq _ _ h).2,by rintro rfl; exact sel⟩
  have no : P.fan T (Graph.single j) e u = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hl => link.ne.symm (uniq _ _ hl).1
  have rt : P.routed T (Graph.single j) e = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun L hl => ?_
    have ch := (mem_routed.mp hl).1
    apply P.chord_ne_spoke l ch sel
    rw [← eq]
    simpa [Graph.single] using (P.chordOf_spec l ch).2
  rw [hubTerm_link link,hubTerm_link link.symm]
  simp [one,no,rt,Graph.single,no']

theorem hubTerm_base (l : P.Laws) (he : e ∈ P.treeEdges T) (link : H.Links e i u) :
    P.hubTerm T ι R x e i e = -R.signs x i false (Fin.castAdd 2 (ι e)) := by
  have no : P.fan T (Graph.single e) e i = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    obtain ⟨_,sel,out⟩ := P.spoke_removed he hk
    have eq : spokeId e i K = e := by simpa [Graph.single] using sel
    exact out (eq.symm ▸ he)
  have rt : P.routed T (Graph.single e) e = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    obtain ⟨ch,on⟩ := P.chordOf_spec l (mem_routed.mp hk).1
    have eq : P.chordOf T K = e := by simpa [Graph.single] using on
    exact ch.not_tree l (eq.symm ▸ he)
  rw [hubTerm_link link]
  simp [no,rt,Graph.single]

end TriangleFree.Forest.Model

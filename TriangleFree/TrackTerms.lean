-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackCases
public import TriangleFree.JointSigns

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T U V : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {D : BookTrack n m}

variable {i u w : Fin n} {j : Fin m}
    (same : ∀ i, H.edge i = G.edge (ι i)) (plan : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange)
    (c : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)


variable (J : P.BookGates T own a b) (R : G.TurnRule M) (Z : J.panel.State)

structure Matches (ι : Fin m → Fin k) (x : Transcript n k) (e : ↥(P.treeEdges T))
    (j : Fin m) : Prop where
  left : ∀ v ∈ T, J.edgeTerm ι R Z x e (firstPort v) j = P.hubTerm T ι R x e.val v j
  right : ∀ v ∈ T, J.edgeTerm ι R Z x e (secondPort v) j = 0
  tips : ∀ v ∉ T, ∀ b, J.edgeTerm ι R Z x e (trackPort v b) j = J.tipTerm ι R Z x e v b j

omit [Fintype β] in
theorem port_neq (ne : i ≠ u) (b c : Fin 2) : trackPort i b ≠ trackPort u c := by
  unfold trackPort firstPort secondPort
  split_ifs
  · exact fun eq => ne (Fin.castAdd_inj.mp eq)
  · exact Tag.slots_ne _ _
  · exact (Tag.slots_ne _ _).symm
  exact fun eq => ne ((Fin.natAdd_inj _).mp eq)

omit [Fintype β] in
theorem port_eq (v : Fin n) (b c : Fin 2) : trackPort v b = trackPort v c ↔ b = c :=
  (tipPos_inj v).eq_iff

omit [Fintype β] in
theorem pulse_sync {q : ℕ} (p t : Fin q) : pulse p p t = 0 := sub_self _

include same c ok

theorem matches_flat
    (zero : ∀ p, J.edgeTerm ι R Z x e p j = 0)
    (hub : ∀ v, P.hubTerm T ι R x e.val v j = 0)
    (off : ∀ v ∉ T, ¬(j ∈ P.envelope e.val ∧ AtSite H j v ∧ M (ι j) ≠ reported x (ι j))) :
    J.Matches R Z ι x e j :=
  ⟨fun v _ => (zero _).trans (hub v).symm,fun _ _ => zero _,
    fun v hv b => (zero _).trans (J.tipTerm_zero same c ok R Z hv (off v hv) b).symm⟩

theorem matches_across (base : H.Links e.val i u) (edge : H.Links j i w)
    (hw : w ∈ T)
    (across : ∀ p, J.edgeTerm ι R Z x e p j =
      R.signs x i false (trackAt ι j) * pulse (firstPort i) (firstPort u) p)
    (hi : P.hubTerm T ι R x e.val i j = -R.signs x i false (trackAt ι j))
    (hu : P.hubTerm T ι R x e.val u j = R.signs x i false (trackAt ι j)) :
    J.Matches R Z ι x e j := by
  obtain ⟨ti,tu⟩ := (link_treeEdges base (mem_treeEdges.mp e.property).1).mp e.property
  constructor
  · intro v _
    rw [across,pulse_formula]
    by_cases vi : i = v
    · subst v
      simp [firstPort,base.ne.symm,hi]
    by_cases vu : u = v
    · subst v
      simp [firstPort,base.ne,hu]
    have miss : v ∉ ({(H.edge e.val).1,(H.edge e.val).2} : Finset (Fin n)) := by
      rcases base with h|h <;> simp [h,Ne.symm vi,Ne.symm vu]
    rw [hubTerm_miss miss]
    simp [firstPort,vi,vu]
  · intro v _
    rw [across,pulse_formula,ite_eq_right (show firstPort u ≠ secondPort v from Tag.slots_ne _ _),ite_eq_right (show firstPort i ≠ secondPort v from Tag.slots_ne _ _),
      sub_zero,mul_zero]
  intro v hv b
  have iv : i ≠ v := fun eq => hv (eq ▸ ti)
  have uv : u ≠ v := fun eq => hv (eq ▸ tu)
  have wv : w ≠ v := fun eq => hv (eq ▸ hw)
  have off : ¬AtSite H j v := fun h => (site_ends edge h).elim iv.symm (Ne.symm wv)
  rw [across,pulse_formula,ite_eq_right (show firstPort u ≠ trackPort v b from port_neq uv 0 b),
    ite_eq_right (show firstPort i ≠ trackPort v b from port_neq iv 0 b),sub_zero,mul_zero,
    J.tipTerm_zero same c ok R Z hv (fun h => off h.2.1)]

theorem matches_leaf (base : H.Links e.val i u) (edge : H.Links j i w)
    (out : w ∉ T) (spoke : j ∈ P.bookSpokes T (fun _ => true) e.val)
    (ne : M (ι j) ≠ reported x (ι j))
    (hi : P.hubTerm T ι R x e.val i j = -R.signs x i false (trackAt ι j))
    (hu : P.hubTerm T ι R x e.val u j = 0) : J.Matches R Z ι x e j := by
  obtain ⟨ti,_⟩ := (link_treeEdges base (mem_treeEdges.mp e.property).1).mp e.property
  obtain ⟨rev,flow⟩ := J.edgeTerm_at same c ok R Z (spoke_envelope spoke) base edge ne
  let r := trackSlot (G.slots (G.double M) false w) (starSlots (answer x w) false)
    (R.turns x w false) (J.tipGroup ι e) (J.tipBits Z e w) (trackAt ι j)
  have loc : J.location ι R Z x e w j = trackPort w r := J.location_out ι R Z x e out j
  constructor
  · intro v hv
    have away : trackPort w r ≠ firstPort v := port_neq (fun eq : w = v => out (eq.symm ▸ hv)) r 0
    rw [flow,loc,pulse_formula,ite_eq_right away]
    by_cases vi : i = v
    · subst v
      simp [hi]
    rw [ite_eq_right (show firstPort i ≠ firstPort v from port_neq vi 0 0),sub_zero,mul_zero]
    by_cases uv : u = v
    · exact uv ▸ hu.symm
    apply Eq.symm
    apply hubTerm_miss
    rcases base with h|h <;> simp [h,Ne.symm vi,Ne.symm uv]
  · intro v hv
    have away : trackPort w r ≠ secondPort v := port_neq (fun eq : w = v => out (eq.symm ▸ hv)) r 1
    rw [flow,loc,pulse_formula,ite_eq_right away,
      ite_eq_right (show firstPort i ≠ secondPort v from Tag.slots_ne i v),sub_zero,mul_zero]
  intro v hv b
  have iv : i ≠ v := fun eq => hv (eq ▸ ti)
  rw [flow,loc,pulse_formula,
    ite_eq_right (show firstPort i ≠ trackPort v b from port_neq iv 0 b),sub_zero]
  by_cases wv : w = v
  · subst v
    have seen := (center_link ι base edge same ne).2
    have diff : G.slots (G.double M) false w (trackAt ι j) ≠
        starSlots (answer x w) false (trackAt ι j) :=
      (G.star_changed (c.coherence ok) c.legal (answer_mem (c.queried seen)) M (ι j)).mpr
        ⟨by rw [← same]; exact at_link edge.symm,ne⟩
    rw [tipTerm,ite_eq_left spoke,LocalTurn.selected,rev,neg_neg]
    change _ = if _ ∧ r = b then _ else _
    by_cases rb : r = b <;> simp [rb,diff,port_eq]
  have off : ¬AtSite H j v := fun h => (site_ends edge h).elim iv.symm (Ne.symm wv)
  rw [ite_eq_right (port_neq wv r b),mul_zero,J.tipTerm_zero same c ok R Z hv
    (fun h => off h.2.1)]

end TriangleFree.Forest.Model.BookGates

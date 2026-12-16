-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardData

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

/-- The spoke at u is determined by the page, the base and u. Only
pages on e will use this selector. -/
noncomputable def spokeId (e : Fin m) (u : Fin n) (K : G.Page) : Fin m :=
  if h : ∃ g w v f, Frame K w u v e f g then h.choose else e

theorem Frame.spoke_id (H : Frame K w u v e f g) : spokeId e u K = g := by
  have ex : ∃ r y z t, Frame K y u z e t r := ⟨g,w,v,f,H⟩
  rw [spokeId,dite_eq_left ex]
  obtain ⟨y,z,t,J⟩ := ex.choose_spec
  have mem := J.turn.mem
  simp only [H.eq,mem_insert,mem_singleton] at mem
  rcases mem with eq|eq|eq
  · have ne := J.H.symm.apart J.E J.F.ne
    exact (ne eq).elim
  · have link : G.Links f y u := eq ▸ J.H
    rcases H.F.cases_ends link with ⟨_,bad⟩|⟨bad,_⟩
    · exact (H.E.ne bad.symm).elim
    · exact (H.H.ne bad).elim
  exact eq

omit [Fintype β] in
theorem Frame.fan_iff (H : Frame K w u v e f g) :
    K ∈ P.fan T X e u ↔ K ∈ P.T ∧ w ∉ T ∧ X g = true := by
  rw [mem_fan]
  constructor
  · rintro ⟨hk,x,out,j,r,z,J,hz⟩
    have eq := J.spoke_id.symm.trans H.spoke_id
    subst z
    obtain rfl := J.H.symm.right_eq H.H.symm
    exact ⟨hk,out,hz⟩
  · rintro ⟨hk,out,sel⟩
    exact ⟨hk,w,out,v,f,g,H,sel⟩

omit [Fintype β] in
theorem fan_frame (link : G.Links e u v) (mem : K ∈ P.fan T X e u ∪ P.fan T X e v) :
    K ∈ P.T ∧ ∃ w ∉ T, ∃ f g, Frame K w u v e f g := by
  rcases mem_union.mp mem with left|right
  · obtain ⟨hk,w,out,j,f,g,H,_⟩ := mem_fan.mp left
    obtain rfl := link.right_eq H.E
    exact ⟨hk,w,out,f,g,H⟩
  · obtain ⟨hk,w,out,j,f,g,H,_⟩ := mem_fan.mp right
    obtain rfl := link.symm.right_eq H.E
    exact ⟨hk,w,out,g,f,H.flip⟩

def AvoidBundle (P : Model G β) (T : Finset (Fin n)) (X : Word m) : Prop :=
  ∀ K, P.Bundle T K → ¬∀ e ∈ K.val, X e = true

theorem AvoidBundle.no_full (avoid : P.AvoidBundle T X) (link : G.Links e u v)
    (he : e ∈ P.treeEdges T) (sel : X e = true) :
    P.fan T X e u ∩ P.fan T X e v = ∅ := by
  apply eq_empty_of_forall_notMem
  intro K h
  obtain ⟨h1,h2⟩ := mem_inter.mp h
  obtain ⟨hk,w,_,f,g,H⟩ := fan_frame link (mem_union_left _ h1)
  have gs := (H.fan_iff.mp h1).2.2
  have fs := (H.flip.fan_iff.mp h2).2.2
  exact avoid K ⟨hk,e,H.mem,he⟩ (by simp [H.eq,sel,fs,gs])

theorem Frame.inside (H : Frame K w u v e f g) (hf : f ∈ P.treeEdges T)
    (hg : g ∈ P.treeEdges T) : w ∈ T ∧ u ∈ T ∧ v ∈ T := by
  obtain ⟨hw,hu⟩ := (link_treeEdges H.H (mem_treeEdges.mp hg).1).mp hg
  exact ⟨hw,hu,((link_treeEdges H.F (mem_treeEdges.mp hf).1).mp hf).2⟩

theorem chords_disjoint_fan (P : Model G β) (T : Finset (Fin n)) (X : Word m) (e : Fin m)
    (i : Fin n) : Disjoint (P.chords T X) (P.fan T X e i) := by
  rw [disjoint_left]
  intro K hk sel
  obtain ⟨_,w,u,v,c,r,z,H,hr,hz,_⟩ := mem_chords.mp hk
  obtain ⟨hw,hu,hv⟩ := H.inside hr hz
  obtain ⟨_,x,out,_,_,t,J,_⟩ := mem_fan.mp sel
  have mem := J.turn.mem
  have hit {q : Fin m} {y z : Fin n} (link : G.Links q y z) (eq : t = q)
      (hy : y ∈ T) (hz : z ∈ T) : False := by
    subst q
    rcases J.H.cases_ends link with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact out hy
    · exact out hz
  simp only [H.eq,mem_insert,mem_singleton] at mem
  rcases mem with eq|eq|eq
  · exact hit H.E eq hu hv
  · exact hit H.F eq hw hv
  · exact hit H.H eq hw hu

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardFrame
public import TriangleFree.ForwardFan

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

/-- A selected internal edge consumes one of the two available slots.
There is room for at most one spoke in any specified incident book. -/
theorem HubPlan.room (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T) (link : G.Links e u v)
    (ch : G.Links f u w) (sel : X f = true) (hw : w ∈ T) :
    (P.fan T X e u).card ≤ 1 := by
  by_contra! h
  exact (R.saturated l ev cap he link h ch sel).1 hw

theorem HubPlan.fan_cap (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T) (link : G.Links e u v) :
    (P.fan T X e u).card + (X e).toNat ≤ 2 := by
  cases sel : X e with
  | false => exact R.fan_card l ev cap he link
  | true =>
    have hv := ((link_treeEdges link (mem_treeEdges.mp he).1).mp he).2
    exact Nat.add_le_add_right (R.room l ev cap he link link sel hv) 1

/-- Two spokes at the center use distinct private edges. The other
partner is therefore absent and has no spokes at the center. -/
theorem HubPlan.available (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (H : Frame K w u v e f g)
    (hf : f ∈ P.treeEdges T) (hg : g ∈ P.treeEdges T) (sel : X e = true)
    (two : 2 ≤ (P.fan T X f w).card) : X g = false ∧ P.Thin T X g := by
  obtain ⟨_,hu,hv⟩ := H.inside hf hg
  have none := R.exclusive l ev cap hf H.F two hg (H.F.apart H.H H.E.ne.symm)
  refine ⟨?_,?_⟩
  · cases h : X g
    · rfl
    · exact ((R.saturated l ev cap hf H.F two H.H h).1 hu).elim
  · intro i j link
    rcases H.H.cases_ends link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [none]
    exact R.room l ev cap hg H.H.symm H.E sel hv

theorem HubPlan.free_partner (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (H : Frame K w u v e f g)
    (hf : f ∈ P.treeEdges T) (hg : g ∈ P.treeEdges T) (sel : X e = true)
    (off : X f = false) :
    ∃ r ∈ P.treeEdges T, r ∈ K.val ∧ X r = false ∧ P.Thin T X r := by
  by_cases two : 2 ≤ (P.fan T X f w).card
  · exact ⟨g,hg,H.turn.mem,R.available l ev cap H hf hg sel two⟩
  refine ⟨f,hf,H.swap.mem,off,?_⟩
  intro i j link
  rcases H.F.cases_ends link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  exact R.room l ev cap hf H.F.symm H.E.symm sel (H.inside hf hg).2.1

/-- Choose all charges independently. No charge can go to an overloaded
book, irrespective of how many other chords use its tree edge. -/
theorem HubPlan.allocate (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X) :
    ∃ pay, P.Allocates T X pay := by
  have pick : ∀ K ∈ P.chords T X, ∃ r ∈ P.treeEdges T, r ∈ K.val ∧ X r = false ∧ P.Thin T X r := by
    intro K hk
    obtain ⟨m,w,u,v,e,f,g,H,hf,hg,sel⟩ := mem_chords.mp hk
    cases off : X f
    · exact R.free_partner l ev cap H hf hg sel off
    cases oth : X g
    · exact R.free_partner l ev cap H.flip hg hf sel oth
    exact (avoid K ⟨m,f,H.swap.mem,hf⟩ (by simp [H.eq,sel,off,oth])).elim
  have inhabited : Nonempty (Fin m) := ⟨d⟩
  choose! pay choice using pick
  exact ⟨pay,choice⟩

theorem HubPlan.routed_room (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (he : e ∈ P.treeEdges T) (link : G.Links e u v)
    (pos : 0 < (P.routed T X e).card) :
    (P.fan T X e u).card ≤ 1 ∨ (P.fan T X e v).card ≤ 1 := by
  obtain ⟨K,hk⟩ := card_pos.mp pos
  obtain ⟨hk,ek⟩ := mem_routed.mp hk
  obtain ⟨_,w,i,j,c,r,z,H,hr,hz,sel⟩ := mem_chords.mp hk
  obtain ⟨_,hi,hj⟩ := H.inside hr hz
  have room {i j : Fin n} (h : G.Links c i j) (mem : j ∈ T) (atEnd : u = i ∨ v = i) :
      (P.fan T X e u).card ≤ 1 ∨ (P.fan T X e v).card ≤ 1 := by
    rcases atEnd with rfl|rfl
    · exact .inl (R.room l ev cap he link h sel mem)
    · exact .inr (R.room l ev cap he link.symm h sel mem)
  simp only [H.eq,mem_insert,mem_singleton] at ek
  rcases ek with rfl|rfl|rfl
  · apply room H.E hj
    rcases link.cases_ends H.E with h|h
    · exact .inl h.1
    exact .inr h.2
  · apply room H.E.symm hi
    rcases link.cases_ends H.F with h|h
    · exact .inr h.2
    exact .inl h.1
  · apply room H.E hj
    rcases link.cases_ends H.H with h|h
    · exact .inr h.2
    exact .inl h.1

end TriangleFree.Forest.Model

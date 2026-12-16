-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardWeight
public import TriangleFree.ForwardData

@[expose] public section

/-! Each selected chord is counted at both tree partners and charged
at just one of them. Summing the local book estimates recovers the
tree-edge and chord weights after removing the hub contributions. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K : G.Page} {X : Word m}
    {pay : G.Page → Fin m}

noncomputable def half (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (e : Fin m) : ℚ :=
  (P.assigned T own (G.edge e).1 + P.assigned T own (G.edge e).2) / 2

theorem half_link (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (H : G.Links e u v) :
    P.half T own e = (P.assigned T own u + P.assigned T own v) / 2 := by
  rcases H with h|h <;> simp only [half,h,add_comm]

def ChordAt (P : Model G β) (T : Finset (Fin n)) (K : G.Page) (e : Fin m) : Prop :=
  ∃ w u v f g, Frame K w u v e f g ∧ f ∈ P.treeEdges T ∧ g ∈ P.treeEdges T

theorem ChordAt.mem (h : P.ChordAt T K e) : e ∈ K.val := by
  obtain ⟨_,_,_,_,_,H,_⟩ := h
  exact H.mem

theorem ChordAt.not_tree (h : P.ChordAt T K e) (l : P.Laws) : e ∉ P.treeEdges T := by
  obtain ⟨_,_,_,f,g,H,hf,hg⟩ := h
  intro he
  exact l.no_triangle ⟨e,H.E,(mem_treeEdges.mp he).1⟩
    ⟨g,H.H.symm,(mem_treeEdges.mp hg).1⟩ ⟨f,H.F.symm,(mem_treeEdges.mp hf).1⟩

theorem ChordAt.unique (h : P.ChordAt T K e) (l : P.Laws) (j : P.ChordAt T K f) : e = f := by
  have em := h.mem
  have out := h.not_tree l
  obtain ⟨_,_,_,_,_,H,hg,hk⟩ := j
  simp only [H.eq,mem_insert,mem_singleton] at em
  rcases em with rfl|rfl|rfl
  · rfl
  · exact (out hg).elim
  · exact (out hk).elim

noncomputable def chordOf (P : Model G β) (T : Finset (Fin n)) (K : G.Page) : Fin m :=
  if h : ∃ e, P.ChordAt T K e then h.choose else
    K.val.min' (by obtain ⟨i,j,k,_,eq⟩ := K.property; exact ⟨i,by simp [eq]⟩)

theorem chordOf_spec (P : Model G β) (l : P.Laws) (hk : K ∈ P.chords T X) :
    P.ChordAt T K (P.chordOf T K) ∧ X (P.chordOf T K) = true := by
  obtain ⟨_,w,u,v,e,f,g,H,hf,hg,sel⟩ := mem_chords.mp hk
  have ch : P.ChordAt T K e := ⟨w,u,v,f,g,H,hf,hg⟩
  have h : ∃ i, P.ChordAt T K i := ⟨e,ch⟩
  rw [chordOf,dite_eq_left h,← ch.unique l h.choose_spec]
  exact ⟨ch,sel⟩

theorem routed_sum {α : Type} [Semiring α] (P : Model G β) (T : Finset (Fin n)) (X : Word m)
    (q : Fin m → α) :
    (∑ e ∈ P.treeEdges T, q e * ((P.routed T X e).card : α)) =
      ∑ K ∈ P.chords T X, ∑ e ∈ P.treeEdges T ∩ K.val, q e := by
  simp only [routed,← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [sum_ite_mem]

theorem Allocates.charged_sum (assign : P.Allocates T X pay) (D : G.Page → ℚ) :
    (∑ e ∈ P.treeEdges T, ∑ K ∈ P.charged T X pay e, D K) =
      ∑ K ∈ P.chords T X, D K := by
  simp only [charged,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun K hk => by simp [(assign K hk).1]

theorem HubPlan.chord_balance (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (ch : P.ChordAt T K e) (hk : K ∈ P.T) :
    P.w e - P.half T own e = P.pagePrice a b K -
      ∑ i ∈ P.treeEdges T ∩ K.val, P.budget a b i / 2 := by
  have out := ch.not_tree l
  obtain ⟨w,u,v,f,g,H,hf,hg⟩ := ch
  have eq : P.treeEdges T ∩ K.val = {f,g} := by
    ext i
    simp only [H.eq,mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hi,h|h|h⟩
      · exact (out (h ▸ hi)).elim
      · exact .inl h
      · exact .inr h
    · rintro (rfl|rfl)
      · exact ⟨hf,.inr (.inl rfl)⟩
      · exact ⟨hg,.inr (.inr rfl)⟩
  have ne := H.F.apart H.H H.E.ne.symm
  rw [eq,sum_insert (by simpa using ne),sum_singleton,P.half_link T own H.E,
    R.chord_weight l ev H hk hf hg]
  ring

theorem HubPlan.forward_sum (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (assign : P.Allocates T X pay) (V F : Fin m → ℚ)
    (localBound : ∀ e ∈ P.treeEdges T, (∑ K ∈ P.charged T X pay e, P.pagePrice a b K) ≤
      P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) + V e - F e) :
    (∑ e ∈ P.treeEdges T, (P.w e - P.half T own e) * bit (X e)) +
      (∑ K ∈ P.chords T X, (P.w (P.chordOf T K) - P.half T own (P.chordOf T K))) +
      (∑ e ∈ P.treeEdges T, F e) ≤ ∑ e ∈ P.treeEdges T, V e := by
  have tree (e) (he : e ∈ P.treeEdges T) : (P.w e - P.half T own e) * bit (X e) =
      P.budget a b e / 2 * bit (X e) := by
    rw [R.tree_weight l ev (G.links_edge e) he,half]
    ring
  have chord := fun K (hk : K ∈ P.chords T X) =>
    R.chord_balance l ev (P.chordOf_spec l hk).1 (mem_chords.mp hk).1
  rw [sum_congr rfl tree,sum_congr rfl chord,sum_sub_distrib]
  have estimate := sum_le_sum localBound
  rw [assign.charged_sum] at estimate
  simp only [mul_sub,sum_sub_distrib,sum_add_distrib] at estimate
  rw [P.routed_sum T X (fun e => P.budget a b e / 2)] at estimate
  linarith only [estimate]

end TriangleFree.Forest.Model

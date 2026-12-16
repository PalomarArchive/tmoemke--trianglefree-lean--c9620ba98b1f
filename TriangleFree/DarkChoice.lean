-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkTwin

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {c : Fin m}

/-- A new invisible chord should prefer an empty book when both
partners are absent in both colors. Common chords stay at the unique
old missing partner. -/
def DarkCandidate (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (K : G.Page) (e : Fin m) :=
  e ∈ P.treeEdges T ∧ e ∈ K.val ∧ M e = false ∧ N e = false ∧
   (M (P.chordOf T K) = false → ¬P.Dry T M e →
     ∀ f ∈ P.treeEdges T, f ∈ K.val → f ≠ e → N f = true)

noncomputable def darkChoice (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (K : G.Page) :=
  if ∀ i ∈ K.val, tint M N i = true then P.wordChoice T N K else
    pickFree (P.DarkCandidate T M N K) (P.anchor T K)

theorem darkChoice_visible (h : P.Sight T M N K) :
    P.darkChoice T M N K = P.wordChoice T N K :=
  ite_eq_left h.2

theorem darkChoice_pay (vis : P.VisiblePay T M N (P.wordChoice T N)) :
    P.VisiblePay T M N (P.darkChoice T M N) := by
  constructor
  · intro K h on
    rw [darkChoice_visible h]
    exact vis.valid K h on
  intro K w u v c e f H h he hf on eq
  rw [darkChoice_visible h] at eq
  exact vis.unmarked H h he hf on eq

theorem chord_frame_at (l : P.Laws) (ch : K ∈ P.chords T N)
    (he : e ∈ P.treeEdges T) (ek : e ∈ K.val) :
    ∃ w u v f, Frame K w u v (P.chordOf T K) e f ∧ f ∈ P.treeEdges T := by
  have nc := (P.chordOf_spec l ch).1.not_tree l
  obtain ⟨w,u,v,i,j,H,hi,hj⟩ := (P.chordOf_spec l ch).1
  simp only [H.eq,mem_insert,mem_singleton] at ek
  rcases ek with rfl|rfl|rfl
  · exact (nc he).elim
  · exact ⟨w,u,v,j,H,hj⟩
  exact ⟨w,v,u,i,H.flip,hi⟩

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
include R l ev hx px

theorem HubPlan.dark_exists (ch : K ∈ P.chords T N)
    (he : e ∈ P.treeEdges T) (ek : e ∈ K.val) (miss : x.1 e = false) (off : N e = false) :
    ∃ i, P.DarkCandidate T x.1 N K i := by
  by_cases ok : P.DarkCandidate T x.1 N K e
  · exact ⟨e,ok⟩
  obtain ⟨w,u,v,f,H,hf⟩ := chord_frame_at l ch he ek
  have bad : ¬ (x.1 (P.chordOf T K) = false → ¬ P.Dry T x.1 e →
      ∀ i ∈ P.treeEdges T, i ∈ K.val → i ≠ e → N i = true) :=
    fun h => ok ⟨he,ek,miss,off,h⟩
  push Not at bad
  obtain ⟨cold,wet,i,hi,ik,diff,no⟩ := bad
  have eq : i = f := by
    have ne : i ≠ P.chordOf T K := fun h => (P.chordOf_spec l ch).1.not_tree l (h ▸ hi)
    simpa [H.eq,ne,diff] using ik
  subst i
  obtain ⟨old,dry⟩ := R.other_dry l ev he hx px H (mem_chords.mp ch).1 hf miss cold wet
  exact ⟨f,hf,H.turn.mem,old,by simpa using no,fun _ bad => (bad dry).elim⟩

theorem HubPlan.dark_invisible (ch : K ∈ P.chords T N)
    (invis : ¬ ∀ i ∈ K.val, tint x.1 N i = true) :
    P.DarkCandidate T x.1 N K (P.darkChoice T x.1 N K) := by
  have bad := invis
  push Not at bad
  obtain ⟨i,hi,miss⟩ := bad
  simp [tint] at miss
  obtain ⟨_,_,_,_,_,_,_,H,he,hf,on⟩ := mem_chords.mp ch
  have hit : i ∈ P.treeEdges T := by
    simp only [H.eq,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simp [on] at miss
    · exact he
    exact hf
  have cand := R.dark_exists l ev hx px ch hit hi miss.1 miss.2
  rw [darkChoice,ite_eq_right invis,pickFree,dite_eq_left cand]
  exact cand.choose_spec

end TriangleFree.Forest.Model

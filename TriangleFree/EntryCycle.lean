-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EntryLayout
public import TriangleFree.BuildRound
public import TriangleFree.Fork
public import TriangleFree.RealTurns
public import TriangleFree.NextRow
public import TriangleFree.Frame

@[expose] public section

/-!
Translate the second cycle into the fixed port layout. A center argument
indexed by a first-cycle visit becomes a copy of that visit's left port.
This preserves the wire involution and the current bits. In particular
the unique disagreement of the trace stays at the same end.
-/

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G H : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

def embedPort : Port n m ⊕ Fin B.k → Port n m ⊕ Port n m :=
  Sum.elim Sum.inl (fun j => .inr (B.C.left j))

theorem embed_injective : Function.Injective B.embedPort := by
  rintro (p | p) (q | q) <;> simp [embedPort,B.C.left_inj.eq_iff]

theorem embed_mate (z : Port n m ⊕ Fin B.k) :
    B.layout.mate (B.embedPort z) = B.embedPort (B.centerMate z) := by
  have mark (i : Fin B.k) : B.layout.marked (B.C.left i) :=
    (B.layout_mark _).mpr ⟨i,rfl⟩
  cases z with
  | inl p =>
    by_cases h : B.layout.marked p
    · obtain ⟨i,rfl⟩ := (B.layout_mark p).mp h
      rw [B.centerMate_mark]
      simp [embedPort,Layout.mate,mark]
    have off (i) : p ≠ B.C.left i := fun e => h ((B.layout_mark _).mpr ⟨i,e.symm⟩)
    rw [centerMate,newMate_other off]
    simp only [embedPort,Sum.elim_inl,Layout.mate,ite_eq_right h]
    rfl
  | inr i =>
    rw [centerMate,newMate_center]
    simp [embedPort,Layout.mate,mark]

namespace NextCycle
variable {B} (N : B.NextCycle H)

def choice (p : Port n m) := decide (p = B.C.left N.i)

theorem single : ∀ g ∈ B.layout.groups, ∃! p, p ∈ g ∧ N.choice p = true := by
  intro g hg
  rw [Finset.mem_singleton.mp hg]
  exact ⟨B.C.left N.i,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),by simp [choice]⟩,
    fun p h => of_decide_eq_true h.2⟩

theorem embed_bits (z : Port n m ⊕ Fin B.k) :
    directions N.U N.choice (B.embedPort z) = B.bits N.U N.i z := by
  cases z <;> simp [embedPort,directions,choice,bits,B.C.left_inj.eq_iff]

noncomputable def round : B.layout.Round N.trace.k where
  C := {
    left := B.embedPort ∘ N.trace.C.left
    right := B.embedPort ∘ N.trace.C.right
    left_inj := B.embed_injective.comp N.trace.C.left_inj
    right_inj := B.embed_injective.comp N.trace.C.right_inj
    separate := fun i j => B.embed_injective.ne (N.trace.C.separate i j)
    wire := fun i => by simp only [Function.comp_apply,B.embed_mate,N.trace.C.wire] }
  visit j := if (N.trace.C.left j).isLeft then none else some (Finset.univ.image B.C.left)
  real := by
    intro j h
    have r : (N.trace.C.left j).isLeft = true := by simpa using h
    obtain ⟨p,q,hp,hq,_⟩ := B.real_visit H N.U N.i N.trace j r
    exact ⟨p,q,by simp [hp,embedPort],by simp [hq,embedPort]⟩
  center := by
    intro j g h
    split at h
    · contradiction
    next hc =>
      obtain ⟨p,q,hp,hq,_⟩ := B.center_visit H N.U N.i N.trace j hc
      obtain rfl := Option.some.inj h
      exact ⟨Finset.mem_singleton_self _,_,Finset.mem_image_of_mem _ (Finset.mem_univ p),
        _,Finset.mem_image_of_mem _ (Finset.mem_univ q),
        by simp [hp,embedPort],by simp [hq,embedPort]⟩
  once := by
    intro j t g hj ht
    apply B.center_unique H N.U N.i N.trace
    · intro r
      simp [r] at hj
    intro r
    simp [r] at ht

theorem round_last : N.round.Last (directions N.U N.choice) := by
  intro j
  change directions N.U N.choice (B.embedPort (N.trace.C.right j)) ≠
    directions N.U N.choice (B.layout.mate (B.embedPort (N.trace.C.right j))) ↔ _
  rw [B.embed_mate,N.embed_bits,N.embed_bits]
  exact N.trace.last j

theorem round_turn (j : Fin N.trace.k) :
    B.layout.turn (Link B.dom H N.U) (directions N.U N.choice)
      (N.round.C.left j) (N.round.C.right j) := by
  change B.layout.turn (Link B.dom H N.U) (directions N.U N.choice)
    (B.embedPort (N.trace.C.left j)) (B.embedPort (N.trace.C.right j))
  by_cases r : (N.trace.C.left j).isLeft = true
  · obtain ⟨p,q,hp,hq,e⟩ := B.real_visit H N.U N.i N.trace j r
    rw [hp,hq]
    exact e
  obtain ⟨p,q,hp,hq,pick⟩ := B.center_visit H N.U N.i N.trace j r
  rw [hp,hq]
  refine ⟨_,Finset.mem_singleton_self _,Finset.mem_image_of_mem _ (Finset.mem_univ p),
    Finset.mem_image_of_mem _ (Finset.mem_univ q),?_⟩
  change N.choice (B.C.left p) ≠ N.choice (B.C.left q)
  rcases pick with ⟨e,ne⟩ | ⟨e,ne⟩ <;> simp [choice,B.C.left_inj.eq_iff,e,ne]

theorem round_away (g : Finset (Port n m)) (hg : g ∈ B.layout.groups) (p : Port n m)
    (hp : p ∈ g) (away : N.round.away p) : N.U p.1 p.2 = N.choice p := by
  obtain ⟨i,rfl⟩ := (B.layout_mark p).mp ⟨g,hg,hp⟩
  have first : Sum.inl (B.C.left i) ≠ N.a := by
    rw [← N.trace.first]
    exact fun e => (away _).1 (congrArg B.embedPort e)
  have last : Sum.inl (B.C.left i) ≠ B.centerMate N.a := by
    obtain ⟨j,hj⟩ := CycleOdd.next_surjective N.trace.k ⟨0,N.trace.positive⟩
    rw [← N.trace.first,← hj,← N.trace.C.wire,B.centerMate_inv]
    exact fun e => (away _).2 (congrArg B.embedPort e)
  have equal : B.bits N.U N.i (.inl (B.C.left i)) =
      B.bits N.U N.i (B.centerMate (.inl (B.C.left i))) := by
    by_contra ne
    obtain ⟨p,eq,off,_⟩ := N.others _ ne first last
    exact (off i).1 (Sum.inl.inj eq).symm
  rw [B.centerMate_mark] at equal
  simpa only [bits,Sum.elim_inl,Sum.elim_inr,choice,B.C.left_inj.eq_iff] using equal

theorem loop : ∃ (k : ℕ) (T : B.layout.Round k), 0 < k ∧ T.Last (directions N.U N.choice) ∧
    (∀ i, B.layout.turn (Link B.dom H N.U) (directions N.U N.choice)
      (T.C.left i) (T.C.right i)) ∧
    ∀ g ∈ B.layout.groups, ∀ p ∈ g, T.away p → N.U p.1 p.2 = N.choice p :=
  ⟨N.trace.k,N.round,N.trace.positive,N.round_last,N.round_turn,N.round_away⟩

end NextCycle
end TriangleFree.Search.FirstCycle

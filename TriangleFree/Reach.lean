-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualRows

@[expose] public section

/-! A shortest hit can be ordered without using a pseudoforest.
For each successive turn, its input is not adjacent to any occurrence
of a later turn. A later input would give a collision. A later output
would allow a shortcut. -/
namespace TriangleFree.Search

structure Network (P : Type*) where
  mate : P → P
  inv : Function.Involutive mate
  edge : P → P → Prop
  sym : ∀ {p q}, edge p q → edge q p
  ok : P → Prop
  paired : ∀ p, ok (mate p) ↔ ok p
  root : P
  bad : ¬ ok root

namespace Network
variable {P : Type*} (N : Network P)

def Root (p : P) := p = N.root ∨ p = N.mate N.root
def Target (p : P) := ¬ N.ok p ∧ ¬ N.Root p

inductive Input : P → Prop
  | start {p} : N.Root p → Input p
  | step {p q} : Input p → N.edge p q → N.ok q → Input (N.mate q)

def Collision := ∃ p q, N.Input p ∧ N.Input q ∧ N.edge p q
def Hit := ∃ p q, N.Input p ∧ N.edge p q ∧ N.Target q

variable [DecidableEq P]
/-- The length counts intermediate wires. Multiplicity of the ports
in a walk need not be recorded. Simplicity will follow from minimality. -/
inductive Walk : P → P → ℕ → Finset P → Prop
  | last {p t} : N.edge p t → N.Target t → Walk p t 0 {p,t}
  | more {p q t k T} : N.edge p q → N.ok q → Walk (N.mate q) t k T →
      Walk p t (k+1) (insert p (insert q T))

/-- The order certified by the lack of shortcuts. -/
inductive Ordered : Finset P → Prop
  | nil : Ordered ∅
  | cons {p q T} : p ∉ T → q ∉ T → N.edge p q →
      (∀ i ∈ T, ¬ N.edge p i) → Ordered T → Ordered (insert p (insert q T))

variable {N} {p q t : P} {k : ℕ} {T : Finset P}

omit [DecidableEq P] in
theorem Root.bad (h : N.Root p) : ¬ N.ok p := by
  rcases h with rfl | rfl
  · exact N.bad
  · exact fun a => N.bad ((N.paired _).mp a)

theorem Input.prepend (hr : N.Input p) (w : N.Walk p t k T) :
    ∃ a l U, N.Root a ∧ N.Walk a t l U := by
  induction hr generalizing k T with
  | start h => exact ⟨_,_,_,h,w⟩
  | step _ e ok ih => exact ih (.more e ok w)

theorem Hit.shortest (h : N.Hit) :
    ∃ a t k T, N.Root a ∧ N.Walk a t k T ∧ ∀ l U, N.Walk a t l U → k ≤ l := by
  classical
  obtain ⟨p,t,hp,e,ht⟩ := h
  obtain ⟨a,l,U,r,w⟩ := hp.prepend (.last e ht)
  have ex : ∃ k, ∃ T, N.Walk a t k T := ⟨l,U,w⟩
  obtain ⟨T,hw⟩ := Nat.find_spec ex
  exact ⟨a,t,_,T,r,hw,fun _ _ h' => Nat.find_min' ex ⟨_,h'⟩⟩

theorem Walk.shortcut (w : N.Walk q t k T) (clear : ¬ N.Collision)
    (hq : N.Input q) (hp : N.Input p) {y : P} (hy : y ∈ T) (use : p = y ∨ N.edge p y) :
    ∃ l U, l ≤ k ∧ N.Walk p t l U := by
  induction w with
  | @last a b e ht =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rcases use with rfl | adj
      · exact ⟨_,_,le_rfl,.last e ht⟩
      · exact (clear ⟨_,_,hp,hq,adj⟩).elim
    · rcases use with rfl | adj
      · exact (clear ⟨_,_,hq,hp,e⟩).elim
      · exact ⟨_,_,le_rfl,.last adj ht⟩
  | @more a b c l U e ok tail ih =>
    simp only [Finset.mem_insert] at hy
    rcases hy with rfl | rfl | rest
    · rcases use with rfl | adj
      · exact ⟨_,_,le_rfl,.more e ok tail⟩
      · exact (clear ⟨_,_,hp,hq,adj⟩).elim
    · rcases use with rfl | adj
      · exact (clear ⟨_,_,hq,hp,e⟩).elim
      · exact ⟨_,_,le_rfl,.more adj ok tail⟩
    obtain ⟨l',U',le,w'⟩ := ih (.step hq e ok) rest
    exact ⟨l',U',Nat.le_succ_of_le le,w'⟩

theorem Walk.ordered (w : N.Walk p t k T) (clear : ¬ N.Collision) (hp : N.Input p)
    (short : ∀ l U, N.Walk p t l U → k ≤ l) : N.Ordered T := by
  induction w with
  | last e _ => exact .cons (by simp) (by simp) e (by simp) .nil
  | @more a b c l U e ok tail ih =>
    have next := Input.step hp e ok
    have deny (i) (hi : i ∈ U) (use : a = i ∨ N.edge a i) : False := by
      obtain ⟨j,V,le,sub⟩ := tail.shortcut clear next hp hi use
      exact Nat.not_succ_le_self _ ((short j V sub).trans le)
    exact .cons (fun h => deny a h (.inl rfl)) (fun h => deny b h (.inr e)) e
      (fun i hi edge => deny i hi (.inr edge))
      (ih next (fun j V sub => Nat.le_of_succ_le_succ (short _ _ (.more e ok sub))))

theorem Walk.ends (w : N.Walk p t k T) : p ∈ T ∧ t ∈ T ∧ N.Target t ∧
    ∀ x ∈ T, x ≠ p → x ≠ t → N.ok x ∧ N.mate x ∈ T := by
  induction w with
  | last _ ht =>
    refine ⟨by simp,by simp,ht,?_⟩
    intro x h hx hy
    simp [hx,hy] at h
  | @more a b c l U e ok tail ih =>
    obtain ⟨first,last,hit,inner⟩ := ih
    refine ⟨by simp,by simp [last],hit,?_⟩
    intro x h hx hy
    simp only [Finset.mem_insert, hx, false_or] at h
    rcases h with rfl | mem
    · exact ⟨ok,by simp [first]⟩
    by_cases h : x = N.mate b
    · subst x
      exact ⟨(N.paired _).mpr ok,by simp [N.inv b]⟩
    have z := inner x mem h hy
    exact ⟨z.1,by simp [z.2]⟩

end Network
end TriangleFree.Search

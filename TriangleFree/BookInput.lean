-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookUpper

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}
variable {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    {f h u : ι → Fin n} {tag : ι → Option (Fin m)} {g : ι → ℚ} {s t : ι}
    {pages : Fin m → Finset G.Page} {q r : ι × ι}

/-- Input prices before moving any spoke. Lone central spokes at b
can receive the entire positive part of the excess. -/
noncomputable def bonus (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (d r z : Fin m) : ℚ :=
  max 0 ((P.w z - P.assigned T own a / 2) - (P.w r - P.assigned T own b / 2) -
    P.budget a b d / 2)

structure BookInput (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (d : Fin m) (A : Finset ι) (f h : ι → Fin n) (orig : ι → Option (Fin m))
    (g : ι → ℚ) (pages : Fin m → Finset G.Page) : Prop where
  fits : FitsTree T f A
  slot : ∀ s ∈ A, P.Restores T (f s) (h s) (orig s)
  unique : ∀ s ∈ A, ∀ t ∈ A, ∀ e, orig s = some e → orig t = some e → s = t
  pay : ∀ s ∈ A, g s ≤ P.face (orig s) ∨ ∃ K r z,
    Frame K (f s) a b d r z ∧ K ∈ P.T ∧ f s ∉ T ∧ h s = b ∧ orig s = some r ∧
    (∀ t ∈ A, orig t ≠ some z) ∧ g s ≤ P.w r + P.bonus T own a b d r z
  listed : ∀ e ∈ P.treeEdges T, ∀ K ∈ pages e, K ∈ P.T ∧ e ∈ K.val
  full : ∀ s ∈ A, ∀ t ∈ A, ∀ w ∉ T, ∀ i j e r z K, Frame K w i j e r z →
    K ∈ P.T → e ∈ P.treeEdges T → orig s = some r → orig t = some z → K ∈ pages e

variable {orig : ι → Option (Fin m)}

theorem Restores.off_tree {z : Option (Fin m)} (r : P.Restores T i j z) (eq : z = some e)
    (he : e ∈ P.treeEdges T) : False := by
  rcases r with ⟨rfl,_⟩|⟨_,_,_,_,_,rfl,H,_,_,out⟩
  · contradiction
  obtain rfl := Option.some.inj eq
  exact out (((link_treeEdges H.H (mem_treeEdges.mp he).1).mp he).1)

/-- A moved spoke still lies on its unique original page. Whenever
another original argument lies on that page, no move took place. -/
def Traced (P : Model G β) (A : Finset ι) (orig : ι → Option (Fin m)) (s : ι)
    (z : Option (Fin m)) (i j : Fin n) : Prop :=
  ∀ e K, z = some e → K ∈ P.T → e ∈ K.val →
    ∃ r, orig s = some r ∧ r ∈ K.val ∧
      ∀ t ∈ A, s ≠ t → ∀ v, orig t = some v → v ∈ K.val → z = orig s ∧ i = j

omit [DecidableEq ι] in
theorem BookInput.choose (D : P.BookInput T own a b d A f h orig g pages)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange) (hs : s ∈ A) :
    ∃ i z, P.Restores T (f s) i z ∧ P.Traced A orig s z (h s) i ∧
      ((h s = i ∧ g s ≤ P.face z) ∨
      (h s = b ∧ i = a ∧ g s + (P.assigned T own a - P.rho a b) ≤ P.face z)) := by
  by_cases le : g s ≤ P.face (orig s)
  · exact ⟨h s,orig s,D.slot s hs,fun e K eq _ ek =>
      ⟨e,eq,ek,fun _ _ _ _ _ _ => ⟨rfl,rfl⟩⟩,.inl ⟨rfl,le⟩⟩
  obtain ⟨K,r,z,H,hk,out,hb,eq,lone,bound⟩ := (D.pay s hs).resolve_left le
  have he := edge_inside R.edge (P.strong_eligible R.strong) (R.sub R.second) (R.sub R.first)
  refine ⟨a,some z,.inr ⟨d,r,z,K,b,rfl,H,hk,he,out⟩,?_,.inr ⟨hb,rfl,?_⟩⟩
  · intro e L hz hl el
    obtain rfl := Option.some.inj hz
    obtain rfl := R.private_spoke l ev H hk he out L hl el
    refine ⟨r,eq,H.swap.mem,?_⟩
    intro t ht ne v vt vk
    simp only [H.eq,mem_insert,mem_singleton] at vk
    rcases vk with rfl|rfl|rfl
    · exact ((D.slot t ht).off_tree vt he).elim
    · exact (ne (D.unique _ hs _ ht _ eq vt)).elim
    · exact (lone t ht vt).elim
  · rw [eq,face] at le
    rw [face,R.central_price l ev]
    unfold bonus at bound
    rcases max_choice (0 : ℚ) ((P.w z - P.assigned T own a / 2) -
        (P.w r - P.assigned T own b / 2) - P.budget a b d / 2) with h0|h1
    · rw [h0,add_zero] at bound
      exact (le bound).elim
    rw [h1] at bound
    linarith only [bound]

end TriangleFree.Forest.Model

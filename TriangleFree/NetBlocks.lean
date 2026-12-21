-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetBlocksBase
public import TriangleFree.VisibleEar

@[expose] public section

/-! The fibers of the doubled edge labeling are precisely the complete
triangle blocks and the remaining singletons, including slack edges. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical

variable {n m : ℕ} (G : Graph n m)

theorem Visible.Reach.propagate {R : Fin n → Fin n → Prop} {A B C : Finset (Fin n)}
    (h : Reach R B C) : Reach R A B ↔ Reach R A C := by
  apply h.transport (P := Reach R A)
  intro U V u v s
  exact ⟨fun k => k.step v.end_tri s,
    fun k => k.step u.end_tri (by rw [inter_comm]; exact s)⟩

theorem Visible.merge_link {R : Fin n → Fin n → Prop} {A B : Finset (Fin n)} {x y : Fin n}
    (_a : Tri R A) (_b : Tri R B) (h : Link R A x y) (k : Link R B x y) :
    Link R A = Link R B := by
  obtain ⟨ne,U,u,xu,yu⟩ := h
  obtain ⟨_,V,v,xv,yv⟩ := k
  have two : 2 ≤ (U ∩ V).card := by
    have sub : ({x,y} : Finset (Fin n)) ⊆ U ∩ V := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> exact mem_inter.mpr ⟨by assumption,by assumption⟩
    simpa [ne] using card_le_card sub
  have ab : Reach R A B := v.propagate.mpr (u.step v.end_tri two)
  have ba : Reach R B A := u.propagate.mpr (v.step u.end_tri (by rw [inter_comm]; exact two))
  have same : Reach R A = Reach R B := by
    funext C
    exact propext ⟨fun g => g.propagate.mp ba,fun g => g.propagate.mp ab⟩
  unfold Link
  rw [same]

variable (M N : DoubleWord n m)

theorem partition_self (e : DLink n m) : e ∈ G.partitionNet M N e := by
  rcases e with ⟨b,i⟩|⟨v,t⟩
  · rw [partitionNet]
    dsimp only
    split
    · rename_i h
      exact (G.block_mem _ _ _ _ _).mpr ⟨rfl,h.choose_spec.2⟩
    · exact mem_singleton_self _
  · exact mem_singleton_self _

theorem block_fiber (b : Bool) (A : Finset (Fin n))
    (t : Tri (G.unionAdj (side M b) (side N b)) A) (e : DLink n m) :
    G.partitionNet M N e = G.block b (G.unionAdj (side M b) (side N b)) A ↔
      e ∈ G.block b (G.unionAdj (side M b) (side N b)) A := by
  constructor
  · intro eq
    rw [← eq]
    exact G.partition_self M N e
  intro h
  rcases e with ⟨a,i⟩|⟨v,u⟩
  · obtain ⟨rfl,l⟩ := (G.block_mem _ _ _ _ _).mp h
    let R := G.unionAdj (side M a) (side N a)
    have k : ∃ U, Tri R U ∧ Link R U (G.edge i).1 (G.edge i).2 := ⟨A,t,l⟩
    rw [partitionNet]
    rw [dite_eq_left k]
    have same := Visible.merge_link k.choose_spec.1 t k.choose_spec.2 l
    ext f
    rcases f with ⟨c,j⟩|⟨v,u⟩
    · rw [G.block_mem,G.block_mem,same]
    · simp [G.block_slack]
  · exact (G.block_slack _ _ _ _ _ h).elim

theorem partition_trivial {e : DLink n m} (h : G.partitionNet M N e = {e})
    (f : DLink n m) (g : G.partitionNet M N f = G.partitionNet M N e) : f = e := by
  have k := G.partition_self M N f
  rwa [g,h,mem_singleton] at k

theorem partitionNet_cases (e : DLink n m) :
    (∀ f, G.partitionNet M N f = G.partitionNet M N e → f = e) ∨
    ∃ b A, Tri (G.unionAdj (side M b) (side N b)) A ∧
      G.partitionNet M N e = G.block b (G.unionAdj (side M b) (side N b)) A := by
  rcases e with ⟨b,i⟩|⟨v,t⟩
  · let R := G.unionAdj (side M b) (side N b)
    by_cases h : ∃ A, Tri R A ∧ Link R A (G.edge i).1 (G.edge i).2
    · obtain ⟨A,t,l⟩ := h
      exact .inr ⟨b,A,t,(G.block_fiber M N b A t _).mpr
        ((G.block_mem _ _ _ _ _).mpr ⟨rfl,l⟩)⟩
    · left
      apply G.partition_trivial M N
      rw [partitionNet]
      rw [dite_eq_right h]
  · exact .inl (G.partition_trivial M N rfl)

theorem partition_singleton (i : Fin m)
    (no : ¬∃ A, Tri (G.unionAdj (first M) (first N)) A ∧
      (G.edge i).1 ∈ A ∧ (G.edge i).2 ∈ A) :
    ∀ e, G.partitionNet M N e = G.partitionNet M N (.inl (false,i)) → e = .inl (false,i) := by
  apply G.partition_trivial M N
  rw [partitionNet]
  dsimp only
  split
  · rename_i h
    obtain ⟨_,_,_,A,g,x,y⟩ := h
    exact (no ⟨A,g.end_tri,x,y⟩).elim
  · rfl

end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleDeficit
public import TriangleFree.SignDegree

@[expose] public section

/-! A selected ordinary incidence inside a triangle component corresponds
to exactly one painted neighbor in that component. Simplicity is needed
for injectivity. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

theorem net_degree_count (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) (X : Word m)
    (x : Fin n) :
    ((univ.filter (fun i => Link R A (G.edge i).1 (G.edge i).2)).filter
      fun i => i ∈ G.starEdges X x).card = Visible.count (G.paint X) (Link R A) (component R A) x := by
  let S := (univ.filter (fun i => Link R A (G.edge i).1 (G.edge i).2)).filter
    fun i => i ∈ G.starEdges X x
  let f (i : Fin m) := if (G.edge i).1 = x then (G.edge i).2 else (G.edge i).1
  have orient (i : Fin m) (hi : i ∈ S) : G.edge i = (x, f i) ∨ G.edge i = (f i, x) := by
    have d := ((G.mem_starEdges X x i).mp (mem_filter.mp hi).2).1
    unfold f
    split
    · left; exact Prod.ext (by assumption) rfl
    · right; exact Prod.ext rfl (d.resolve_left (by assumption))
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    have a := G.ordered i
    have b := G.ordered j
    apply G.simple
    rcases orient i hi with h|h <;> rcases orient j hj with g|g <;>
      rw [h] at a ⊢ <;> rw [g] at b ⊢ <;> rw [e] at a ⊢
    · exact (a.asymm b).elim
    · exact (a.asymm b).elim
  have eq : S.image f = (component R A).filter (fun y => Link R A x y ∧ G.paint X x y = true) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have l := (mem_filter.mp (mem_filter.mp hi).1).2
      have link : Link R A x (f i) := by
        rcases orient i hi with e|e <;> rw [e] at l
        · exact l
        · exact link_sym _ _ _ _ l
      obtain ⟨B,h,_,fy⟩ := link.2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,B,h,fy⟩,link,?_⟩
      rw [paint,decide_eq_true_eq]
      exact ⟨i,((G.mem_starEdges X x i).mp (mem_filter.mp hi).2).2,orient i hi⟩
    · intro hy
      obtain ⟨l,p⟩ := (mem_filter.mp hy).2
      rw [paint,decide_eq_true_eq] at p
      obtain ⟨i,hi,e⟩ := p
      have d : y ≠ x := l.1.symm
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,?_⟩
      · rcases e with e|e <;> rw [e]
        · exact l
        · exact link_sym _ _ _ _ l
      · rcases e with e|e <;> simp [e,hi]
      · rcases e with e|e <;> simp [f,e,d]
  unfold Visible.count
  rw [← eq,card_image_of_injOn inj]

theorem net_slot_count (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) (M : DoubleWord n m)
    (b : Bool) (x : Fin n) :
    (∑ i ∈ univ.filter (fun i => Link R A (G.edge i).1 (G.edge i).2),
      (G.slots M b x (Fin.castAdd 2 i)).toNat) =
    Visible.count (G.paint (side M b)) (Link R A) (component R A) x := by
  rw [← G.net_degree_count R A _ x, card_filter]
  exact sum_congr rfl fun i _ => by simp [Bool.toNat]

end TriangleFree.Graph

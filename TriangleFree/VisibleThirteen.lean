-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShortPath
public import TriangleFree.LongPath
public import TriangleFree.VisibleComponent

@[expose] public section

/-! A longest square path through the seed either covers the component,
or a triangle crosses its boundary. In the latter case the only possible
obstructions to extending the path occur on at most five path vertices. -/
namespace TriangleFree.Graph
open Finset
namespace Visible
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {A : Finset α}

private theorem seedPath (t : Tri R A) : ∃ p, Sq R A p 3 := by
  let f : A ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using t.1)
  let p (i : ℕ) := (f.symm ⟨i%3,by omega⟩).val
  have inj (i j) (hi : i < 3) (hj : j < 3) (e : p i = p j) : i = j := by
    have e' := congrArg Fin.val (f.symm.injective (Subtype.ext e))
    exact (Nat.mod_eq_of_lt hi).symm.trans (e'.trans (Nat.mod_eq_of_lt hj))
  refine ⟨p,inj,fun i j hi hj d => t.2 _ (Subtype.property (f.symm _)) _
    (Subtype.property (f.symm _)) (fun e => d.1 (inj i j hi hj e)),?_⟩
  intro x hx
  let r := f ⟨x,hx⟩
  refine mem_image.mpr ⟨r.val,mem_range.mpr r.isLt,?_⟩
  unfold p
  rw [show (⟨r.val%3,_⟩ : Fin 3) = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)]
  exact congrArg Subtype.val (f.symm_apply_apply ⟨x,hx⟩)

theorem thirteen [Fintype α] (sym : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬ R x x) (small : Small R)
    (tips : ∀ x y, R x y → ∀ S : Finset α, (∀ z ∈ S, R x z ∧ R y z) → S.card ≤ 2)
    (ban : ∀ p, ¬ Track R p) (t : Tri R A) : (component R A).card ≤ 13 := by
  classical
  let lengths := (range 14).filter fun k => ∃ p, Sq R A p k
  have seed : 3 ∈ lengths := mem_filter.mpr ⟨mem_range.mpr (by decide),seedPath t⟩
  obtain ⟨k,hk,top⟩ := lengths.exists_max_image id ⟨_,seed⟩
  obtain ⟨hk',p,hp⟩ := mem_filter.mp hk
  have hi := mem_range.mp hk'
  have lo : 3 ≤ k := top _ seed
  have no (q) (g : Sq R A q (k+1)) : False := by
    by_cases next : k+1 < 14
    · have h : k+1 ≤ k := top _ (mem_filter.mpr ⟨mem_range.mpr next,q,g⟩)
      omega
    exact ban q ⟨fun i j a b => g.inj i j (by omega) (by omega),
      fun i j a b => g.adj i j (by omega) (by omega)⟩
  by_cases all : component R A ⊆ (range k).image p
  · exact (card_le_card all).trans (card_image_le.trans (by rw [card_range]; omega))
  obtain ⟨x,hx,y,hy,z,hz,w,hw,d,e,a,b,c,f,g⟩ := fan_escape hp.cover all
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl',rfl⟩ := mem_image.mp hz
  have out (u) (hu : u < k) (eq : p u = w) : False :=
    hw (mem_image.mpr ⟨u,mem_range.mpr hu,eq⟩)
  have hi'' := mem_range.mp hi'
  have hj := mem_range.mp hj'
  have hl := mem_range.mp hl'
  have ij : i ≠ j := fun r => d (congrArg p r)
  rcases lt_or_gt_of_ne ij with lt | gt
  · by_cases s : k ≤ 5
    · exact (short_path_bound sym irr small tips hp lo s no i j lt hj w out e c f g).trans
        (by decide)
    obtain ⟨q,hq⟩ := hp.longExtend sym irr small (by omega) lt hj hl out e a b c f
    exact (no q hq).elim
  · by_cases s : k ≤ 5
    · rw [insert_comm] at g
      exact (short_path_bound sym irr small tips hp lo s no j i gt hi'' w out
        (sym _ _ e) f c g).trans (by decide)
    obtain ⟨q,hq⟩ := hp.longExtend sym irr small (by omega) gt hi'' hl out (sym _ _ e) b a f c
    exact (no q hq).elim
end Visible

open Visible
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}

theorem visible_thirteen (a : G.Feasible M) (b : G.Feasible N) (rigid : G.Rigid M N)
    (t : Tri (G.unionAdj M N) A) :
    (component (G.unionAdj M N) A).card ≤ 13 := by
  classical
  apply thirteen _ _ (G.small_union a b) _ (fun _ h => G.resplit a b h rigid) t
  · intro x y e
    rw [unionAdj,G.paint_symm M,G.paint_symm N]
    exact e
  · intro x
    simp [unionAdj,paint_irrefl]
  · intro x y e S sub
    apply le_trans _ (G.at_most_two a b rigid e)
    exact card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _,sub z hz⟩

end TriangleFree.Graph

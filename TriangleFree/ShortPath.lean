-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathCore
public import TriangleFree.VisibleFan

@[expose] public section

/-! Consider a square path on three to five vertices and a new triangle
attached to its vertices i and j. Index the new vertex by k. There are just
nineteen choices of (k,i,j), including pairs i,j that need a chord.

A vertex with five neighbours or an edge with three common neighbours
contradicts the hypotheses. Otherwise we can reorder all k+1 vertices
to obtain a longer square path, except for the two attachments (5,0,4)
and (5,1,3). Each gives a triangle with three distinct tips. -/
namespace TriangleFree.Graph.Visible

namespace ShortPath

private def edge (k i j u v : ℕ) : Prop :=
  (u < k ∧ v < k ∧ Near u v) ∨
  (u = i ∧ v = j) ∨ (u = j ∧ v = i) ∨
  (u = k ∧ (v = i ∨ v = j)) ∨ (v = k ∧ (u = i ∨ u = j))

private instance (i j : ℕ) : Decidable (Near i j) := by unfold Near; infer_instance
private instance (i j : Fin 6) : Decidable (FanPair i j) := by unfold FanPair; infer_instance
private instance (k i j u v : ℕ) : Decidable (edge k i j u v) := by
  unfold edge
  infer_instance

/-- New path order, or the three centre vertices followed by the three tips.
The identity is used when we can simply append the last vertex. -/
private def order (k i j : ℕ) : ℕ → ℕ :=
  let l := match k,i,j with
    | 3,0,1 => [2,0,1,3]
    | 3,0,2 => [1,0,2,3]
    | 4,0,1 => [3,2,1,0,4]
    | 4,0,2 => [3,1,2,0,4]
    | 4,1,3 => [0,2,1,3,4]
    | 5,0,1 => [4,3,2,1,0,5]
    | 5,0,4 => [0,2,4,1,3,5]
    | 5,1,3 => [1,2,3,0,4,5]
    | _,_,_ => [0,1,2,3,4,5]
  fun a => l[a]?.getD 0

private def cert (k i j : ℕ) : Prop :=
  let e := edge k i j
  let q := order k i j
  (k = 5 ∧ ∃ x : Fin 6, ∀ y : Fin 6, x ≠ y → e x y) ∨
  (k = 4 ∧ ∀ x : Fin 5, x.val ≠ i → x.val ≠ j → e i x ∧ e j x) ∨
  ((∀ x : Fin (k+1), q x ≤ k) ∧
   (∀ x y : Fin (k+1), q x = q y → x = y) ∧
   (∀ y : Fin (k+1), ∃ x : Fin (k+1), q x = y.val) ∧
   ((∀ x y : Fin (k+1), Near x y → e (q x) (q y)) ∨
    (k = 5 ∧ q 0 = i ∧ q 2 = j ∧ ∀ x y : Fin 6, FanPair x y → e (q x) (q y))))

private instance (k i j : ℕ) : Decidable (cert k i j) := by
  unfold cert
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem check : ∀ k i j : Fin 6, 3 ≤ k.val → i < j → j < k → cert k i j := by
  decide +kernel
end ShortPath

open Finset ShortPath

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {A : Finset α}

private theorem to_center (sym : ∀ x y, R x y → R y x)
    {a b c w : α} (d : a ≠ b) (e : b ≠ c) (f : a ≠ c)
    (ab : R a b) (bc : R b c) (ac : R a c) (hw : Reach R A {a,c,w}) :
    Reach R A {a,b,c} := by
  refine hw.step ⟨?_,?_⟩ ?_
  · rw [card_insert_of_notMem (show a ∉ ({b,c} : Finset α) by simp [d,f]),card_pair e]
  · simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) h <;>
      first | exact (h rfl).elim | assumption | exact sym _ _ (by assumption)
  · exact one_lt_card.mpr ⟨a,by simp,c,by simp,f⟩

/-- A maximal short square path with an outside attachment can only
occur in a component with at most seven vertices. -/
theorem short_path_bound [Fintype α]
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x) (small : Small R)
    (tips : ∀ x y, R x y → ∀ S : Finset α, (∀ z ∈ S, R x z ∧ R y z) → S.card ≤ 2)
    {k : ℕ} {p : ℕ → α} (hp : Sq R A p k) (lo : 3 ≤ k) (hi : k ≤ 5)
    (no : ∀ q, ¬ Sq R A q (k+1)) (i j : ℕ) (hij : i < j) (hj : j < k)
    (w : α) (out : ∀ l, l < k → p l ≠ w)
    (e : R (p i) (p j)) (wi : R (p i) w) (wj : R (p j) w)
    (hw : Reach R A {p i,p j,w}) : (component R A).card ≤ 7 := by
  let v : ℕ → α := fun u => if u < k then p u else w
  have iv (x y : ℕ) (hx : x ≤ k) (hy : y ≤ k) (h : v x = v y) : x = y := by
    dsimp only [v] at h
    split_ifs at h with a b b
    · exact hp.inj _ _ a b h
    · exact (out _ a h).elim
    · exact (out _ b h.symm).elim
    · omega
  have vi : v i = p i := ite_eq_left (by omega)
  have vj : v j = p j := ite_eq_left hj
  have vk : v k = w := ite_eq_right (by omega)
  have edges (x y : ℕ) (h : ShortPath.edge k i j x y) : R (v x) (v y) := by
    rcases h with ⟨a,b,c⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
    · simpa only [v,ite_eq_left a,ite_eq_left b] using hp.adj _ _ a b c
    all_goals simp only [vi,vj,vk]
    all_goals first | assumption | exact sym _ _ (by assumption)
  have c : cert k i j :=
    check ⟨k,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ lo hij hj
  rcases c with ⟨rfl,x,full⟩ | ⟨rfl,three⟩ | ⟨bound,inj,onto,case⟩
  · let f : Fin 6 → α := fun y => v y
    have fi : Function.Injective f := fun a b h => Fin.ext (iv a b (by omega) (by omega) h)
    have h := small (f x) ((univ.erase x).image f) (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact edges _ _ (full y (mem_erase.mp hy).1.symm))
    rw [card_image_of_injective _ fi,card_erase_of_mem (mem_univ _)] at h
    simp at h
  · let f : Fin 5 → α := fun y => v y
    have fi : Function.Injective f := fun a b h => Fin.ext (iv a b (by omega) (by omega) h)
    let a : Fin 5 := ⟨i,by omega⟩
    let b : Fin 5 := ⟨j,by omega⟩
    have ba : b ≠ a := fun h => hij.ne' (congrArg Fin.val h)
    have h := tips (p i) (p j) e (((univ.erase a).erase b).image f) (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨yb,ya⟩ := mem_erase.mp hy
      obtain ⟨u,t⟩ := three y (fun h => (mem_erase.mp ya).1 (Fin.ext h)) (fun h => yb (Fin.ext h))
      rw [← vi,← vj]
      exact ⟨edges _ _ u,edges _ _ t⟩)
    rw [card_image_of_injective _ fi,card_erase_of_mem (mem_erase.mpr ⟨ba,mem_univ _⟩),
      card_erase_of_mem (mem_univ _)] at h
    simp at h
  · let q := order k i j
    let u : ℕ → α := fun x => v (q x)
    have iu (x y : ℕ) (hx : x < k+1) (hy : y < k+1) (h : u x = u y) : x = y := by
      have eq := iv _ _ (bound ⟨x,hx⟩) (bound ⟨y,hy⟩) h
      exact congrArg Fin.val (inj ⟨x,hx⟩ ⟨y,hy⟩ eq)
    rcases case with path | ⟨rfl,qi,qj,fan⟩
    · apply (no u _).elim
      refine ⟨iu,fun x y hx hy n => edges _ _ (path ⟨x,hx⟩ ⟨y,hy⟩ n),?_⟩
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hp.cover hz)
      have yk := mem_range.mp hy
      obtain ⟨x,hx⟩ := onto ⟨y,by omega⟩
      change q x = y at hx
      exact mem_image.mpr ⟨x,mem_range.mpr x.isLt,by simp only [u,hx,v,ite_eq_left yk]⟩
    · let f : Fin 6 → α := fun x => u x
      have fi : Function.Injective f := fun x y h => Fin.ext (iu x y x.isLt y.isLt h)
      have ad (x y : Fin 6) (n : FanPair x y) : R (f x) (f y) := edges _ _ (fan _ _ n)
      have fr : Reach R A {f 0,f 2,w} := by
        change q 0 = i at qi
        change q 2 = j at qj
        change Reach R A {v (q 0),v (q 2),w}
        rwa [qi,qj,vi,vj]
      have h := to_center sym (fi.ne (by decide)) (fi.ne (by decide)) (fi.ne (by decide))
        (ad 0 1 (by decide)) (ad 1 2 (by decide)) (ad 0 2 (by decide)) fr
      rw [h.rebase]
      exact fan_bound sym irr small f fi ad rfl

end TriangleFree.Graph.Visible

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageData

@[expose] public section

/-! Edges in either orientation, single-coordinate edits and capacity accounting. -/
namespace TriangleFree.Graph
variable {n m : ℕ} {G : Graph n m} {e f : Fin m} {u v a : Fin n}

def Links (G : Graph n m) (e : Fin m) (u v : Fin n) : Prop :=
  G.edge e = (u,v) ∨ G.edge e = (v,u)

theorem Links.symm (h : G.Links e u v) : G.Links e v u := Or.symm h

theorem Links.ne (h : G.Links e u v) : u ≠ v := by
  have he := G.ordered e
  rcases h with h | h <;> rw [h] at he
  · exact he.ne
  · exact he.ne'

theorem Links.unique (h : G.Links e u v) (g : G.Links f u v) : e = f := by
  have he := G.ordered e
  have hf := G.ordered f
  apply G.simple
  rcases h with h | h <;> rcases g with g | g <;> rw [h] at he ⊢ <;> rw [g] at hf ⊢
  · exact (he.not_ge hf.le).elim
  · exact (he.not_ge hf.le).elim

theorem Links.right_eq (h : G.Links e u v) (g : G.Links e u a) : v = a := by
  have ne := h.ne
  rcases h with h | h <;> rcases g with g | g <;> rw [h] at g <;> simp_all

theorem Links.apart (h : G.Links e u v) (g : G.Links f u a) (ne : v ≠ a) : e ≠ f :=
  fun eq => ne (h.right_eq (eq.symm ▸ g))

theorem Links.incidence (h : G.Links e u v) (i : Fin n) :
    G.incidence i e = if i = u ∨ i = v then 1 else 0 := by
  rcases h with h | h <;> simp only [Graph.incidence, h] <;> simp [eq_comm, or_comm]

theorem links_edge (G : Graph n m) (e : Fin m) : G.Links e (G.edge e).1 (G.edge e).2 :=
  Or.inl rfl

def put (X : Word m) (e : Fin m) (b : Bool) : Word m := Function.update X e b

@[simp] theorem put_self (X : Word m) (e : Fin m) (b : Bool) : put X e b e = b :=
  Function.update_self _ _ _

theorem put_of_ne {f e : Fin m} (h : f ≠ e) (X : Word m) (b : Bool) :
    put X e b f = X f := Function.update_of_ne h _ _

theorem value_put (w : Vec m) (X : Word m) (e : Fin m) (b : Bool) :
    value w (put X e b) = value w X + w e * (bit b - bit (X e)) := by
  unfold value
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.add_sum_erase _ (fun i => w i * bit (X i)) (Finset.mem_univ e)]
  have he : ∑ i ∈ Finset.univ.erase e, w i * bit (put X e b i) =
      ∑ i ∈ Finset.univ.erase e, w i * bit (X i) :=
    Finset.sum_congr rfl fun i hi => by rw [put_of_ne (Finset.mem_erase.mp hi).1]
  rw [he, put_self]
  ring

theorem degree_put (G : Graph n m) (X : Word m) (e : Fin m) (b : Bool) (v : Fin n) :
    G.degree (put X e b) v = G.degree X v + G.incidence v e * (bit b - bit (X e)) :=
  value_put _ _ _ _

theorem degree_nonneg_page (G : Graph n m) (X : Word m) (v : Fin n) :
    0 ≤ G.degree X v := by
  unfold degree value
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (by unfold incidence; split <;> norm_num) (by unfold bit; split <;> norm_num)

theorem Links.le_degree (h : G.Links e u v) {X : Word m} (he : X e = true) :
    1 ≤ G.degree X u := by
  have hn := degree_nonneg_page G (put X e false) u
  rw [degree_put, he, h.incidence] at hn
  simp [bit] at hn
  linarith

theorem Links.absent (h : G.Links e u v) {X : Word m} (hX : G.degree X u ≤ 0) :
    X e = false := by
  cases hx : X e
  · rfl
  · linarith [h.le_degree hx]

theorem Avoids.remove {T : Finset G.Page} {X : Word m} (h : G.Avoids T X) (e : Fin m) :
    G.Avoids T (put X e false) := by
  intro K hK sel
  apply h K hK
  intro f hf
  specialize sel f hf
  by_cases hfe : f = e
  · simp [hfe] at sel
  · rwa [put_of_ne hfe] at sel

end TriangleFree.Graph

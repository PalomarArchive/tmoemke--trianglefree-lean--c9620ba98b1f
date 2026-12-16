-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestRoute

@[expose] public section

/-! Insert an entire path in a solution with the prescribed reservations.
Only paths of one edge need the extra check for common neighbours. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v : Fin n} {U : Finset (Fin n)} {W B L : ℚ} {e : Fin m}
    {x : Word m × β} {r s : Vec n}

def Missing (G : Graph n m) (X : Word m) (i k : Fin n) : Prop :=
  ∀ t, G.Links t i k → X t = false

def Clear (G : Graph n m) (X : Word m) (i k : Fin n) : Prop :=
  ∀ a f g, G.Links f i a → G.Links g k a → X f = true → X g = true → False

omit [Fintype β] in
theorem clear_after (h : G.Links e i j) (ne : i ≠ k) (jk : j ≠ k)
    (miss : Missing G x.1 i k) (hj : G.degree x.1 j ≤ 0) :
    Missing G (put x.1 e true) j k ∧ Clear G (put x.1 e true) j k := by
  have st := Only.starts hj h.symm
  refine ⟨fun _ ht => st.absent ht ne.symm, ?_⟩
  intro v t u ht hu xt xu
  obtain rfl := st _ _ ht xt
  have hne := hu.symm.apart h jk.symm
  rw [put_of_ne hne, miss u hu.symm] at xu
  cases xu

theorem Route.single (p : P.Route i k U W B L) (hi : i = k) : U = {i} ∧ W = 0 := by
  cases p with
  | point => exact ⟨rfl,rfl⟩
  | step _ _ hno tail => exact (hno (hi.symm ▸ tail.last)).elim

theorem Route.insert_path (p : P.Route i k U W B L) (hx : P.Valid s x) (nr : ∀ a, 0 ≤ r a)
    (eq : r + del U = s + (slot i + slot k))
    (miss : Missing G x.1 i k) (clear : U = {i,k} → Clear G x.1 i k) :
    ∃ y, P.Valid r y ∧ P.pay y = P.pay x + W := by
  induction p generalizing s x with
  | @point i =>
    rw [del_single] at eq
    rw [add_right_cancel eq]
    exact ⟨_,hx, by simp⟩
  | @step i j k U W B L e h ht hi t ih =>
    let s' := s - (slot i + slot j)
    have hsum : s = s' + (slot i + slot j) := by simp [s']
    have eq' : r + del U = s' + (slot j + slot k) := by
      rw [del_insert_slot hi] at eq
      rw [hsum] at eq
      apply add_right_cancel (b := slot i + slot i)
      rw [add_assoc, eq]
      ac_rfl
    have ik : i ≠ k := fun he => hi (he.symm ▸ t.last)
    rw [hsum] at hx
    by_cases hj : j = k
    · subst k
      obtain ⟨hu,rwgt⟩ := t.single rfl
      have safe := hx.1.put_safe h (clear (by rw [hu]))
      obtain ⟨hy,py⟩ := P.place h hx (miss e h) safe
      rw [hu, del_single] at eq'
      rw [rwgt,add_zero,add_right_cancel eq']
      exact ⟨_,hy,py⟩
    · have hfree : G.degree x.1 j ≤ 0 := by
        have hb := congrFun eq' j
        have hc := hx.2 j
        simp [del,slot,t.first,h.ne.symm,hj] at hb hc
        linarith [nr j,P.O.nonneg x.2 j]
      obtain ⟨hy,py⟩ := P.place h hx (h.symm.absent hfree) (hx.1.put_free h.symm hfree)
      obtain ⟨mis',cl'⟩ := clear_after (x := x) h ik hj miss hfree
      obtain ⟨z,hz,pz⟩ := ih hy eq' mis' (fun _ => cl')
      exact ⟨_,hz,by rw [pz,py,add_assoc]⟩

end TriangleFree.Forest.Model

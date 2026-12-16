-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectBase
public import TriangleFree.OccupyStack

@[expose] public section

/-! Independent tables may use the same locations. Their product counts
all occurrences and adds the individual scores. Only the indices in the
finite family enter either the feasibility condition or the sums. -/
namespace TriangleFree.Forest.Tag
open Finset

theorem units_append {n l k : ℕ} (f : Fin l → Fin n) (g : Fin k → Fin n)
    (X : Word (l+k)) (v : Fin n) :
    units (Fin.append f g) X v = units f (first X) v + units g (second X) v := by
  have eq := congrFun (load_append f g X) v
  rw [Pi.add_apply,← units_cast,← units_cast,← units_cast] at eq
  exact_mod_cast eq

theorem realizes_sum {ι α : Type} [DecidableEq ι] [Nonempty α] {n : ℕ}
    (E : Finset ι) (D : ι → α → Prop) (cnt : ι → α → Fin n → ℕ) (val : ι → α → ℚ)
    (ok : ∀ i ∈ E, Realizes (D i) (cnt i) (val i)) :
    Realizes (fun a : ι → α => ∀ i ∈ E, D i (a i))
      (fun a v => ∑ i ∈ E, cnt i (a i) v) (fun a => ∑ i ∈ E, val i (a i)) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨0,⟨⟨Fin.elim0,{fun _ => false},fun _ => 0,?_,?_,?_⟩⟩⟩
    · exact fun _ _ _ _ i => Fin.elim0 i
    · intro _ _
      exact ⟨fun _ => false,by simp,by funext v; simp [units],by simp⟩
    · intro _ _
      exact ⟨fun _ => a,by simp,by funext v; simp [units],by simp⟩
  | @insert i E hi ih =>
    obtain ⟨l,⟨p⟩⟩ := ok i (mem_insert_self _ _)
    obtain ⟨k,⟨q⟩⟩ := ih (fun j hj => ok j (mem_insert_of_mem hj))
    refine ⟨l+k,⟨⟨Fin.append p.loc q.loc,product p.S q.S,sumScore p.F q.F,
      exchange_product p.exchange q.exchange,?_,?_⟩⟩⟩
    · intro a ha
      obtain ⟨X,hX,cX,vX⟩ := p.read (a i) (ha _ (mem_insert_self _ _))
      obtain ⟨Y,hY,cY,vY⟩ := q.read a (fun j hj => ha j (mem_insert_of_mem hj))
      have fst : first (Fin.append X Y) = X := by
        funext j
        exact Fin.append_left _ _ _
      have snd : second (Fin.append X Y) = Y := by
        funext j
        exact Fin.append_right _ _ _
      refine ⟨Fin.append X Y,?_,?_,?_⟩
      · rw [mem_product,fst,snd]
        exact ⟨hX,hY⟩
      · funext v
        rw [sum_insert hi,units_append,fst,snd]
        exact congrArg₂ (· + ·) (congrFun cX v) (congrFun cY v)
      · rw [sum_insert hi,sumScore,fst,snd]
        exact add_le_add vX vY
    · intro W hW
      obtain ⟨hX,hY⟩ := (mem_product _ _ _).mp hW
      obtain ⟨x,hx,cx,vx⟩ := p.write _ hX
      obtain ⟨a,ha,ca,va⟩ := q.write _ hY
      let b := Function.update a i x
      have at_i : b i = x := Function.update_self _ _ _
      have old (j : ι) (hj : j ∈ E) : b j = a j :=
        Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
      refine ⟨b,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rwa [at_i]
        · rw [old j hj]
          exact ha j hj
      · funext v
        rw [sum_insert hi,at_i,units_append]
        have eq := sum_congr (rfl : E = E)
          (show ∀ j ∈ E, cnt j (b j) v = cnt j (a j) v by intro j hj; rw [old j hj])
        rw [eq]
        exact congrArg₂ (· + ·) (congrFun cx v) (congrFun ca v)
      · rw [sum_insert hi,at_i,sumScore]
        have eq := sum_congr (rfl : E = E)
          (show ∀ j ∈ E, val j (b j) = val j (a j) by intro j hj; rw [old j hj])
        rw [eq]
        exact add_le_add vx va

end TriangleFree.Forest.Tag

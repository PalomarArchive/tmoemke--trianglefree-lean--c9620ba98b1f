-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectBase
public import TriangleFree.TollExchange

@[expose] public section

/-! Two terminal positions per vertex suffice to encode every feasible
degree word. The maximum over the fiber admits exchange, and a
maximizer supplies the ordinary graph word in the reverse direction. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n : ℕ}

theorem two_positions (d : Fin n → ℕ) (cap : ∀ i, d i ≤ 2) :
    ∃ A : Word (n + n), d = units (Fin.append (id : Fin n → Fin n) id) A := by
  refine ⟨Fin.append (fun i => decide (1 ≤ d i)) (fun i => decide (2 ≤ d i)),?_⟩
  funext i
  rw [units,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,id_eq,sum_ite_eq',mem_univ,ite_true]
  have h := cap i
  rcases (show d i = 0 ∨ d i = 1 ∨ d i = 2 by omega) with hz|ho|ht <;> simp [*]

end TriangleFree.Forest.Tag

namespace TriangleFree.Graph
open Finset Forest
variable {n m : ℕ} (G : Graph n m)

theorem toll_count (X : Word m) (v : Fin n) :
    ((∑ e ∈ univ.filter (fun e => X e = true), Model.countAt G v e : ℕ) : ℚ) = G.degree X v := by
  rw [sum_filter,Nat.cast_sum,degree,value]
  exact sum_congr rfl fun e _ => by cases X e <;> simp [bit,Model.countAt_cast]

theorem toll_table (w : Vec m) (D : G.Page → ℚ) (η : Vec n)
    (pos : ∀ K, 0 ≤ D K) (nn : ∀ v, 0 ≤ η v) :
    Tag.Realizes (fun X : Word m => ∀ v, G.degree X v ≤ 2)
      (fun X v => ∑ e ∈ univ.filter (fun e => X e = true), Model.countAt G v e)
      (G.toll w D η) := by
  let loc : Fin (n + n) → Fin n := Fin.append id id
  let cnt := fun (X : Word m) (v : Fin n) =>
    ∑ e ∈ univ.filter (fun e => X e = true), Model.countAt G v e
  have eq (X : Word m) (A : Word (n + n)) :
      cnt X = Tag.units loc A ↔ G.degree X = Tag.load loc A := by
    rw [funext_iff,funext_iff]
    exact forall_congr' fun v => by
      rw [← Tag.units_cast,← G.toll_count,Nat.cast_inj]
  refine ⟨n+n,⟨⟨loc,G.terminalSet loc,G.terminalPay loc (G.toll w D η),
    G.terminal_exchange loc _ (G.toll_swap w D η pos nn),?_,?_⟩⟩⟩
  · intro X cap
    have le (i) : cnt X i ≤ 2 := by
      have h := cap i
      rw [← G.toll_count] at h
      exact_mod_cast h
    obtain ⟨A,ha⟩ := Tag.two_positions _ le
    have slots : G.Slots loc A X := ⟨cap,(eq X A).mp ha⟩
    obtain ⟨mem,bound⟩ := G.slot_le loc (G.toll w D η) slots
    exact ⟨A,mem,ha,bound⟩
  intro A ha
  obtain ⟨X,slots,score⟩ := G.slot_max loc (G.toll w D η) ha
  exact ⟨X,slots.1,(eq X A).mpr slots.2,score.le⟩

end TriangleFree.Graph

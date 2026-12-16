-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeTriangleValue

@[expose] public section

/-! Triangle exchange at arbitrary common arity and the actual six-bit
gate. Two consecutive slots are assigned to each vertex. -/
namespace TriangleFree.TriangleGate
open Finset
variable {m : ℕ} {r : Fin m → Fin 3} {ok : Fin m → Prop} {X Y : Word m} {i : Fin m}

theorem Accepts.transfer_bit (hx : Accepts r ok X) (hy : Accepts r ok Y)
    (hi : X i = true) (yi : Y i = false) :
    ∃ j, i ≠ j ∧ X j ≠ Y j ∧ Accepts r ok (flip X i j) ∧ Accepts r ok (flip Y i j) := by
  have di : X i ≠ Y i := by simp [hi,yi]
  rcases lt_or_ge (loads r Y (r i)) (loads r X (r i)) with gt | le
  · obtain ⟨b,d,en,sx,sy⟩ := transfer hx.2 hy.2 (r i) gt
    obtain ⟨j,ne,rj,xj,yj⟩ := partner hi yi en
    have dj : X j ≠ Y j := by rw [xj,yj]; cases d <;> decide
    exact ⟨j,ne,dj,hx.flip_ok hy di dj ne (by rw [rj,hi,xj]; exact sx),
      hy.flip_ok hx di.symm dj.symm ne (by rw [rj,yi,yj]; exact sy)⟩
  · have swapped : ∃ j, i ≠ j ∧ r j = r i ∧ X j = false ∧ Y j = true := by
      by_contra! no
      apply le.not_gt
      refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,by simp [hi,yi]⟩
      by_cases same : i = j
      · subst j; simp [hi,yi]
      by_cases rb : r j = r i
      · cases h : X j
        · simp [rb,no j same rb h]
        · cases Y j <;> simp [rb]
      · simp [rb]
    obtain ⟨j,ne,rj,xj,yj⟩ := swapped
    have dj : X j ≠ Y j := by simp [xj,yj]
    have shiftEq (x : Counts) (c : Fin 3) (p : Bool) : shift x c c p (!p) = x := by
      funext u
      by_cases h : c = u <;> cases p <;> simp [shift,direction,h]
    exact ⟨j,ne,dj,hx.flip_ok hy di dj ne
        (by rw [rj,hi,xj,show shift (loads r X) (r i) (r i) true false = _ from
            shiftEq (loads r X) (r i) true]; exact hx.2),
      hy.flip_ok hx di.symm dj.symm ne
        (by rw [rj,yi,yj,show shift (loads r Y) (r i) (r i) false true = _ from
            shiftEq (loads r Y) (r i) false]; exact hy.2)⟩

theorem exchange {S : Finset (Word m)} (dom : ∀ X, X ∈ S ↔ Accepts r ok X)
    (w : Vec m) : Exchange S (value w) := by
  intro X hx Y hy i di
  have x := (dom X).mp hx
  have y := (dom Y).mp hy
  cases a : X i <;> cases b : Y i
  · exact (di (a.trans b.symm)).elim
  · obtain ⟨j,ne,dj,fy,fx⟩ := y.transfer_bit x b a
    exact ⟨j,ne.symm,dj.symm,(dom _).mpr fx,(dom _).mpr fy,
      (Dual.flip_preserves_value w di dj.symm).le⟩
  · obtain ⟨j,ne,dj,fx,fy⟩ := x.transfer_bit y a b
    exact ⟨j,ne.symm,dj,(dom _).mpr fx,(dom _).mpr fy,
      (Dual.flip_preserves_value w di dj).le⟩
  · exact (di (a.trans b.symm)).elim

def vertex (i : Fin 6) : Fin 3 := ⟨i.val / 2,by omega⟩

noncomputable def domain : Finset (Word 6) := univ.filter (fun X => valid (loads vertex X))

theorem mem_domain (X : Word 6) : X ∈ domain ↔ Accepts vertex (fun _ => True) X := by
  simp [domain,Accepts]

theorem triangle_exchange (w : Vec 3) :
    Exchange domain (value (fun i => prices w (vertex i))) :=
  exchange mem_domain _

theorem triangle_realize {X : Word 6} (h : X ∈ domain) :
    ∃ Z, Proper Z ∧ loads vertex X = deg Z ∧
      ∀ w, value (fun i => prices w (vertex i)) X = value w Z := by
  obtain ⟨Z,hZ,e⟩ := realizes ((mem_domain X).mp h).2
  exact ⟨Z,hZ,e.symm,fun w => value_equation vertex w e.symm⟩

end TriangleFree.TriangleGate

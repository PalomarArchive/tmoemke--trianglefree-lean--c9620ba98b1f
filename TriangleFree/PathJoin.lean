-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathSeparate
public import TriangleFree.PathAppend

@[expose] public section

/-!
Expose the new sibling at a consuming visit. The old top coordinate
is not an exterior coordinate. Its partner was exterior and is now
in the new test. This applies whichever child retains its index.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m h k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {v : Fin n} {i j : Fin m}
    {out : Word m → Fin (h+1) → ZMod 2} {ori : Word m → Bool} {l : Fin (h+1)}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m} {L : List (ParitySite m)}

structure Consumption (step : X.Step T Y r) (s : ParitySite m) (v : Fin n)
    (i j : Fin m) (L : List (ParitySite m)) : Prop where
  mem : s ∈ T.sites X.A v
  order : (i = s.i ∧ j = s.j) ∨ (i = s.j ∧ j = s.i)
  pair : L.Pairwise ParitySite.Apart
  sub : ∀ t ∈ L, t ∈ T.sites X.A v ∧ s.Apart t
  split : ∀ U, T.proj X.A v U = s.project (ParitySites.project L U)

namespace Consumption
variable {step : X.Step T Y r} (C : Consumption step s v i j L)
    (V : X.PathView (v,i) out ori l)
include C

theorem used : ¬T.away (v,i) := by
  obtain ⟨a,hl,hr,_⟩ := T.mem_sites X.A C.mem
  intro off
  rcases C.order with ⟨eq,_⟩ | ⟨eq,_⟩
  · exact (off a).1 (by rw [hl,eq])
  exact (off a).2 (by rw [hr,eq])

theorem sibling : j ∈ V.exterior := by
  rcases C.order with ⟨eq,eq'⟩ | ⟨eq,eq'⟩
  · exact V.outside_site s C.mem step (.inr eq') (by rw [eq,eq']; exact s.distinct.symm)
  exact V.outside_site s C.mem step (.inl eq') (by rw [eq,eq']; exact s.distinct)

theorem remote : V.Outside L := by
  intro t ht
  obtain ⟨mem,a,b,c,d⟩ := C.sub t ht
  refine ⟨V.outside_site t mem step (.inl rfl) ?_,V.outside_site t mem step (.inr rfl) ?_⟩
  · rcases C.order with ⟨e,_⟩ | ⟨e,_⟩
    · rw [e]; exact a.symm
    rw [e]; exact c.symm
  rcases C.order with ⟨e,_⟩ | ⟨e,_⟩
  · rw [e]; exact b.symm
  rw [e]; exact d.symm

theorem outside_top (clean : V.Clean) : s.i ∉ V.exterior.erase j ∧ s.j ∉ V.exterior.erase j := by
  have off : i ∉ V.exterior := clean.2
  rcases C.order with ⟨e,h⟩ | ⟨e,h⟩ <;> simp [← e,← h,off]

theorem retained (clean : V.Clean) (Z : Word m) (hZ : Z ∈ D v) (u : Fin m)
    (ne : u ≠ s.i) :
    Y.B.f v Z u = if u ∈ V.exterior.erase j then V.projected L Z u else false := by
  have eq : Y.B.f v Z = s.project (ParitySites.project L (X.B.f v Z)) := by
    rw [step.sites]
    exact C.split _
  rw [eq]
  by_cases e : u = s.j
  · rw [e,s.erased,ite_eq_right (C.outside_top V clean).2]
  have both : u ≠ i ∧ u ≠ j := by
    rcases C.order with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,ne,e]
  rw [s.outside _ ne e,V.projected_linear clean (C.remote V) C.pair Z hZ u both.1]
  simp [both.2]

theorem output_eq (clean : V.Clean) (U : Word m) (hu : U ∈ D v) :
    Y.B.f v U s.i = xor s.reference (xor (X.B.f v U i) (V.projected L U j)) := by
  have sibling : V.projected L U j = X.B.f v U j := by
    have ne : j ≠ i := fun e => clean.2 (e ▸ C.sibling V)
    rw [V.linear U hu j ne,ite_eq_left (C.sibling V),PathView.projected,Function.comp_apply]
    apply ParitySites.outside
    intro t ht
    obtain ⟨_,a,b,c,d⟩ := C.sub t ht
    rcases C.order with ⟨_,e⟩ | ⟨_,e⟩
    · rw [e]; exact ⟨c,d⟩
    rw [e]; exact ⟨a,b⟩
  rw [step.sites,sibling]
  change ParitySites.project (T.sites X.A v) (X.B.f v U) s.i = _
  rw [(ParitySites.simultaneous (T.sites_pairwise X.A v) _ _ C.mem).1]
  rcases C.order with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  rw [a,b,Bool.xor_comm (X.B.f v U s.j)]

theorem new_test (clean : V.Clean) (path : X.CleanPath (v,i) out ori)
    (U : Word m) (hu : U ∈ D v) :
    (if xor s.reference (V.ref (Fin.last h)) then (1:ZMod 2) else 0) +
      parity (insert j (V.tests (Fin.last h))) (V.projected L U) = Y.output (v,s.i) U := by
  have read := V.projected_read clean (C.remote V) U hu _ (Fin.le_last l)
  have miss := Finset.disjoint_left.mp (clean.1 (Fin.last h)) (C.sibling V)
  rw [site_grow _ _ _ _ _ _ miss read,path.top U hu]
  change _ + ((if X.B.f v U i then (1:ZMod 2) else 0) + _) =
    if Y.B.f v U s.i then (1:ZMod 2) else 0
  rw [C.output_eq V clean U hu]
  cases s.reference <;> cases X.B.f v U i <;> cases V.projected L U j <;> decide

end Consumption
end TriangleFree.Search.Position

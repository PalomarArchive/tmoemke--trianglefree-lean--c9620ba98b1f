-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathJoin

@[expose] public section

/-!
Extend every existing exposure by one level. The old top now has
strictly positive frozen weight. The new top is charged zero and
is exposed directly by the incoming turn.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m h k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {v : Fin n} {i j : Fin m}
    {out : Word m → Fin (h+1) → ZMod 2} {ori : Word m → Bool} {l : Fin (h+1)}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m} {L : List (ParitySite m)}

theorem path_slots (u : Fin (h+2)) :
    u = Fin.last (h+1) ∨ ∃ e : Fin (h+1), u = e.castSucc := by
  by_cases eq : u.val = h+1
  · exact .inl (Fin.ext eq)
  exact .inr ⟨⟨u.val,by omega⟩,rfl⟩

theorem Consumption.view {step : X.Step T Y r} (C : Consumption step s v i j L)
    (path : X.CleanPath (v,i) out ori) (pos : X.Positive) (l : Fin (h+1)) :
    ∃ V : Y.PathView (v,s.i) (Y.over (v,s.i) out) ori l.castSucc, V.Clean := by
  obtain ⟨V,clean⟩ := path.views l
  obtain ⟨F,a,ex,fib,nn,low,frozen⟩ := V.freeze step path pos clean (C.remote V)
  let Q := insert j (V.tests (Fin.last h))
  let c := xor s.reference (V.ref (Fin.last h))
  have side (u) (hu : u ∈ V.exterior.erase j) : u ∈ V.exterior := (Finset.mem_erase.mp hu).2
  refine ⟨⟨V.projected L,F,grow V.tests Q,grow V.ref c,grow a 0,V.left,V.right,
    V.exterior.erase j,V.ne,by rw [grow_old,V.pair],?_,?_,C.retained V clean,?_,?_,?_,?_,?_,ex,?_⟩,
    ?_,(C.outside_top V clean).1⟩
  · intro u
    rcases path_slots u with rfl | ⟨e,rfl⟩
    · rw [grow_end]
      exact ⟨Finset.mem_insert_of_mem (V.nested _).1,Finset.mem_insert_of_mem (V.nested _).2⟩
    rw [grow_old]
    exact V.nested _
  · exact ⟨fun h => V.off.1 (side _ h),fun h => V.off.2 (side _ h)⟩
  · intro U hu u hl
    rcases path_slots u with rfl | ⟨e,rfl⟩
    · rw [Y.over_last,siteBit,grow_end,grow_end]
      exact C.new_test V clean path U hu
    rw [Y.over_old,siteBit,grow_old,grow_old]
    exact V.projected_read clean (C.remote V) U hu e hl
  · intro U hu
    rw [Y.over_branch]
    exact V.projected_child (C.remote V) _ hu
  · intro u
    rcases path_slots u with rfl | ⟨e,rfl⟩
    · rw [grow_end]
    rw [grow_old]
    exact nn e
  · intro u hu
    rcases path_slots u with rfl | ⟨e,rfl⟩
    · rw [grow_end]
    rw [grow_old]
    exact low e hu
  · intro _
    rw [grow_old]
    exact frozen (.inr C.used)
  · rw [fees_grow]
    exact fib
  intro u
  refine Finset.disjoint_left.mpr fun x hx => ?_
  change x ∉ grow V.tests Q u
  rcases path_slots u with rfl | ⟨e,rfl⟩
  · rw [grow_end]
    exact fun mem => Finset.disjoint_left.mp (clean.1 _) (side _ hx)
      ((Finset.mem_insert.mp mem).resolve_left (Finset.mem_erase.mp hx).1)
  rw [grow_old]
  exact Finset.disjoint_left.mp (clean.1 _) (side _ hx)

theorem Step.extend_path (step : X.Step T Y r) (path : X.CleanPath (v,i) out ori)
    (pos : X.Positive) (hs : s ∈ T.sites X.A v) (child : i = s.i ∨ i = s.j) :
    Y.CleanPath (v,s.i) (Y.over (v,s.i) out) ori := by
  obtain ⟨R,pair,sub,split⟩ := separate_site (T.sites_pairwise X.A v) hs
  obtain ⟨j,order⟩ : ∃ j, (i = s.i ∧ j = s.j) ∨ (i = s.j ∧ j = s.i) :=
    child.elim (fun a => ⟨s.j,.inl ⟨a,rfl⟩⟩) (fun b => ⟨s.i,.inr ⟨b,rfl⟩⟩)
  have C : Consumption step s v i j R := ⟨hs,order,pair,sub,split⟩
  refine ⟨step.site_mark hs,fun U _ => Y.over_last _ _ U,?_⟩
  intro u
  rcases path_slots u with rfl | ⟨e,rfl⟩
  · refine step.top_view hs child (fun U _ => Y.over_last _ _ U) ?_
    intro U hu
    rw [Y.over_top,path.top U hu]
    change decide ((if X.B.f v U i then (1:ZMod 2) else 0) ≠ 0) = X.B.f v U i
    cases X.B.f v U i <;> decide
  exact C.view path pos e

theorem Step.first_path (step : X.Step T Y r) (hs : s ∈ T.sites X.A v) :
    Y.CleanPath (v,s.i) (fun U (_ : Fin 1) => Y.output (v,s.i) U)
      (fun U => X.B.f v U s.i) := by
  refine ⟨step.site_mark hs,fun _ _ => rfl,fun u => ?_⟩
  rw [show u = Fin.last 0 from Fin.ext (by simp)]
  exact step.top_view hs (.inl rfl) (fun _ _ => rfl) (by intro U _; simp [branchBit])

end TriangleFree.Search.Position

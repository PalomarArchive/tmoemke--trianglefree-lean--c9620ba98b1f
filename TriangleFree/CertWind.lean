-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertView
public import TriangleFree.CertPull

@[expose] public section

/-!
Repeatedly pull back the final table. A column untouched by the
interval keeps its previous height. Each other column takes the
height of the row of its first visit in the interval.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual TriangleFree.Dual.Reorder
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {Z : Position W D K}
    {L : Fin n → List (ParitySite m)} {R : List (Row n m)}
    {p q : Port n m → ℝ} {J : Fin n → List (ParitySite m × ℝ)}

def Touched (L : List (ParitySite m)) (i : Fin m) :=
  ∃ s ∈ L, i = s.i ∨ i = s.j

theorem Pull.wind (hist : X.Pull Y L R p q) (view : Y.View Z q J)
    (tail : Y.GateStack (fun _ => Finset.univ) Z.cut) :
    ∃ N, X.View Z p N ∧ (∀ v, (N v).map Prod.fst = L v ++ (J v).map Prod.fst) ∧
      ∀ v i, (¬Touched (L v) i ∧ pathHeight (N v) i = pathHeight (J v) i) ∨
        (Touched (L v) i ∧ ∃ a ∈ R, pathHeight (N v) i = Z.rowHeight a) := by
  induction hist generalizing J with
  | start => exact ⟨_,view,fun _ => rfl,fun _ _ => .inl ⟨by simp [Touched],rfl⟩⟩
  | move _ act ih => exact ih ⟨view.paid,view.nonneg,view.marks,view.height⟩ ((GateStack.move .start act).append tail)
  | @push A B M U a b k T r prev pos step ih =>
    have link : A.GateStack (fun _ => Finset.univ) B :=
      .push .start step (fun _ _ _ => Finset.mem_univ _)
    obtain ⟨N,hn,sites,cols⟩ := ih (step.before_view view tail) (link.append tail)
    refine ⟨N,hn,fun v => ?_,fun v i => ?_⟩
    · rw [sites,beforeList,List.map_append,block_map,List.append_assoc]
    rcases cols v i with ⟨clear,eq⟩ | ⟨hit,c,hc,e⟩
    · by_cases away : T.away (v,i)
      · refine .inl ⟨?_,eq.trans (Step.before_out (X := A) away)⟩
        rintro ⟨s,hs,h⟩
        rcases List.mem_append.mp hs with old | used
        · exact clear ⟨s,old,h⟩
        obtain ⟨j,l,w,_⟩ := T.mem_sites A.A used
        rcases h with rfl | rfl
        · exact (away j).1 l.symm
        exact (away j).2 w.symm
      obtain ⟨s,hs,hi⟩ := step.site_of_used away
      exact .inr ⟨⟨s,List.mem_append_right _ hs,hi⟩,_,List.mem_append_right _ List.mem_cons_self,
        eq.trans (step.before_in view away)⟩
    obtain ⟨s,hs,hi⟩ := hit
    exact .inr ⟨⟨s,List.mem_append_left _ hs,hi⟩,c,List.mem_append_left _ hc,e⟩

theorem Pull.bound {H : ℝ} (hist : X.Pull Z.cut L R p Z.p) (pos : 0 < H)
    (lower : ∀ a ∈ R, Z.rowHeight a < H) :
    ∃ N, X.View Z p N ∧ (∀ v, (N v).map Prod.fst = L v) ∧
      ∀ v i, pathHeight (N v) i < H := by
  obtain ⟨N,view,sites,cols⟩ := hist.wind (.initial Z) .start
  refine ⟨N,view,fun v => by simpa using sites v,fun v i => ?_⟩
  rcases cols v i with ⟨_,eq⟩ | ⟨_,a,ha,eq⟩
  · exact eq.trans_lt pos
  exact eq.trans_lt (lower a ha)

end
end TriangleFree.Search.Cut

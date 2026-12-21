-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.DecisionSpec
public import BitMatch.Normal
public import BitMatch.OuterSpec
public import TriangleFree.Existence

@[expose] public section

/-!
For any polynomially constructible exact lift, a complete round needs
no additional oracle. The witness reply in the proof is used solely
to show equality with the update specified in the graph development.
-/
namespace BitMatch.Caller
open TriangleFree Turing.MultiTapeTM ComputableInPolyTime

abbrev Builder := Dense.Input → List (List ℚ)
variable (k : ℕ) (build : Builder)

def update : Outer.Update := fun x => choose (plan k build x) x.2

theorem update_time (h : ComputableInPolyTime build Dense.src (encList vEnc)) :
    Outer.Timed (update k build) := by
  have result := choose_time.comp ((plan_time k build h).prod (snd Raw.inputEnc bEnc))
  exact result

theorem update_short : Outer.Short (update k build) := by
  intro p
  rw [update,choose_length]
  exact le_max_right _ _

theorem update_eq {n m d r : ℕ} (G : Graph n m) (M : Word m) (w : Vec m)
    (L : Lift m d r) (hd : (cells k (n,m)).length = d)
    (hb : build (n, List.ofFn (fun i => ((G.edge i).1.val, (G.edge i).2.val)), List.ofFn M) =
      List.ofFn fun i => List.ofFn (Fin.append (L.edgeRow i) (L.auxRow i)))
    (hx : Exact G.family M (G.cone M L)) :
    ∃ (K : Vec m → Prop) (ans : Reply m), Exact G.family M K ∧ Correct M K w ans ∧
      update k build (Outer.input G w, List.ofFn M) = List.ofFn (advance M ans) := by
  obtain ⟨ans,ha⟩ := exists_correct hx w
  refine ⟨_,ans,hx,ha,?_⟩
  rw [update,Outer.input,plan_spec k build G M w L hd hb]
  exact choose_spec G M L w hx ans ha

end BitMatch.Caller

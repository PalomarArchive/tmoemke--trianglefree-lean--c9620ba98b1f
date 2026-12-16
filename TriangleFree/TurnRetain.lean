-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainPick

@[expose] public section

namespace TriangleFree.Graph.TurnRule
open Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {T : Finset G.Page}
    {P Q : G.Page} {K : TurnKey n m} {i j : Fin m} {v : Fin n} {R : G.TurnRule M}

/-- The chosen pair and common vertex depend on the indicated key only.
The edge-disjointness hypothesis is needed even at high-degree vertices. -/
def selected (G : Graph n m) (M : Word m) (T : Finset G.Page)
    (K : TurnKey n m) (v : Fin n) (i j : Fin m) :=
  ∃ P ∈ T, P.val ⊆ K.1 ∧ ∃ h : Nonempty (Selection P M K), (Classical.choice h).turn v i j

theorem selected_pair (sep : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint P.val Q.val)
    (K : TurnKey n m) (v : Fin n) : Prescription (selected G M T K v) := by
  constructor
  · rintro i j ⟨P,hp,sub,c,act⟩
    exact ⟨P,hp,sub,c,((Classical.choice c).disjoint v).swap act⟩
  · rintro i j ⟨P,_,_,c,act⟩
    exact ((Classical.choice c).disjoint v).free act
  rintro i j k ⟨P,hp,_,c,act⟩ ⟨Q,hq,_,d,other⟩
  have eq : P = Q := by
    by_contra ne
    exact disjoint_left.mp (sep P hp Q hq ne) ((Classical.choice c).valid act).1
      ((Classical.choice d).valid other).1
  subst Q
  exact ((Classical.choice c).disjoint v).unique act other

def augment (R : G.TurnRule M) (sep : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint P.val Q.val)
    (away : R.Outside T) : G.TurnRule M where
  pair K v i j := R.pair K v i j ∨ selected G M T K v i j
  pairs K v := by
    have no {i j k} (h : R.pair K v i j) (e : selected G M T K v i k) : False := by
      obtain ⟨P,hp,_,c,act⟩ := e
      exact away K v i j h P hp ((Classical.choice c).valid act).1
    have p := selected_pair (M := M) sep K v
    exact ⟨fun h => h.imp (R.pairs K v).swap p.swap,
      fun h => h.elim (R.pairs K v).free p.free,
      fun h y => h.elim (fun a => y.elim ((R.pairs K v).unique a) (fun b => (no a b).elim))
        (fun a => y.elim (fun b => (no b a).elim) (p.unique a))⟩
  valid K v i j := by
    rintro (h|⟨P,_,sub,c,act⟩)
    · exact R.valid K v i j h
    obtain ⟨hi,h⟩ := (Classical.choice c).valid act
    exact ⟨sub hi,h⟩

theorem augmented (sep : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint P.val Q.val)
    (away : R.Outside T) (h : R.pair K v i j) : (R.augment sep away).pair K v i j := .inl h

theorem augment_protects (hm : G.Feasible M)
    (sep : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint P.val Q.val) (away : R.Outside T) :
    (R.augment sep away).Protects T := by
  intro P hp K ok sub vis
  have h := choose_selection hm ok vis
  let c := Classical.choice h
  exact ⟨c.blue,c.left,c.red,c.right,c.b0,c.b1,c.r1,c.r0,c.site,.inr
    ⟨P,hp,sub,h,rfl,.inl ⟨rfl,rfl⟩⟩⟩

theorem retained (hm : G.Feasible M) (sep : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint P.val Q.val) :
    ∃ R : G.TurnRule M, R.Protects T := by
  have away : (G.noTurns M).Outside T := fun _ _ _ _ h => False.elim h
  exact ⟨_,augment_protects hm sep away⟩

end TriangleFree.Graph.TurnRule

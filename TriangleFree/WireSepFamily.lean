-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireSepTile

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m : ℕ}

namespace Tile
variable {G : Graph n m} {w : Vec m} {ι : Type} [Fintype ι]
    {E : ι → Finset (Fin m)} {ok : ι → Word m → Prop}
    (t : ∀ i, Tile G w (E i) (ok i))

def panel : Panel n where
  I := ι
  cell i := (t i).cell
  mate := id
  loc i j := some ((t i).loc j)
  inv _ := rfl
  free _ _ _ _ := rfl

/-- All occurrences are tracked at their own cell, including the contribution
of each cell at a vertex shared with multiple other cells. -/
structure Represents (X : Word m) (A : (panel t).State) : Prop where
  ok_at : ∀ i, ok i X
  admissible : (panel t).Valid A
  load : ∀ i v, (∑ j, if (t i).loc j = v then bit (A i j) else 0) =
    ∑ e ∈ E i, G.incidence v e * bit (X e)
  gain : ∀ i, (t i).cell.F (A i) = ∑ e ∈ E i, w e * bit (X e)

theorem read_all {X : Word m} (good : ∀ i, ok i X) :
    ∃ A : (panel t).State, Represents t X A := by
  choose A mem loads score using fun i => (t i).read X (good i)
  exact ⟨A,good,⟨mem,fun _ => rfl⟩,loads,score⟩

/-- Every edge belongs to one specified cell. This enforces full coverage
and prevents conflicting selections. -/
def Partition (E : ι → Finset (Fin m)) : Prop :=
  ∀ e, ∃! i, e ∈ E i

theorem write_all (cover : Partition E) {A : (panel t).State}
    (valid : (panel t).Valid A) : ∃ X, Represents t X A := by
  choose Y good loads score using fun i : ι => (t i).write (A i) (valid.1 i)
  let X : Word m := fun e => Y (cover e).choose e
  have eq (i) (e) (mem : e ∈ E i) : Y i e = X e :=
    congrArg (fun j => Y j e) ((cover e).choose_spec.2 i mem)
  refine ⟨X,fun i => (t i).valid _ _ (eq i) (good i),valid,?_,?_⟩
  · intro i v
    rw [loads]
    exact sum_congr rfl fun e he => by rw [eq i e he]
  intro i
  rw [score]
  exact sum_congr rfl fun e he => by rw [eq i e he]

theorem Partition.sum (cover : Partition E) (f : Vec m) :
    (∑ i, ∑ e ∈ E i, f e) = ∑ e, f e := by
  have all : univ.biUnion E = univ := by
    refine eq_univ_of_forall fun e => ?_
    obtain ⟨i,hi,_⟩ := cover e
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have disjoint : Set.PairwiseDisjoint (↑(univ : Finset ι)) E := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun e hi hj => ne ((cover e).unique hi hj)
  rw [← sum_biUnion disjoint,all]

variable {t} {X : Word m} {A : (panel t).State}

theorem Represents.load_eq (h : Represents t X A) (cover : Partition E) (v : Fin n) :
    (panel t).load A v = G.degree X v := by
  change (∑ i, ∑ j, if some ((t i).loc j) = some v then bit (A i j) else 0) = _
  simp only [Option.some.injEq,h.load]
  exact cover.sum _

theorem Represents.score_eq (h : Represents t X A) (cover : Partition E) :
    (panel t).score A = value w X := by
  change (∑ i, (t i).cell.F (A i)) = _
  rw [sum_congr rfl (fun i _ => h.gain i)]
  exact cover.sum _

end Tile
end TriangleFree.Wiring

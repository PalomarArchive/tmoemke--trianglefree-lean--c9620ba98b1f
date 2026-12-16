-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveDirection
public import TriangleFree.LiveTrace

@[expose] public section

/-!
Between two changes of the layout, order the search first by the
number of unreached incidences and then by the number of dormant
centers that decrease. A price event strictly reduces this rank if
the search is still quiet.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {Z : Assignment n m}

namespace Quiet
variable (Q : X.Quiet a bad)
local notation "N" => X.net a bad

def down := Q.rule.finish.exists.choose

theorem done : Q.rule.Finished Q.down := Q.rule.finish.exists.choose_spec

theorem down_le : Q.down.card ≤ n*m := by
  have h := Finset.card_le_univ Q.down
  have inj := Fintype.card_le_of_injective
    (fun p : Subtype (X.Asleep (N).Input) => p.val) Subtype.val_injective
  simpa [Dual.Port] using h.trans inj

def missing (X : Position W D K) (a) (bad : X.bits a ≠ X.bits (X.L.mate a)) :=
  Finset.univ.filter fun p => ¬ (X.net a bad).Input p

def rank := (missing X a bad).card * (n*m+1) + Q.down.card

theorem rank_bound : Q.rank + 1 ≤ (2*(n*m)+1)*(n*m+1) := by
  have h : (missing X a bad).card ≤ 2*(n*m) := by
    simpa [Dual.Port,two_mul] using Finset.card_le_univ (missing X a bad)
  rw [rank,Nat.add_mul,one_mul]
  have := Nat.mul_le_mul_right (n*m+1) h
  have := Q.down_le
  omega

/-- Identify the two dormant index types using only equality of
the reached sets. The turn relations themselves may differ. -/
theorem reindex (I : Port n m ⊕ Port n m → Prop) (same : (N).Input = I) :
    ∃ M : Dormant ℝ (Port n m) (Subtype (X.Asleep I)), ∃ E,
      M.Finished E ∧ E.card = Q.down.card ∧ M.owner = X.ownerOf I ∧
      M.selected = Subtype.val ∧ M.base = X.raw (N) ∧ M.turn = Link X.S X.current X.A := by
  subst I
  exact ⟨Q.rule,Q.down,Q.done,rfl,rfl,rfl,rfl,rfl⟩

theorem shrink_down {t : ℝ} (seg : X.LiveSegment (Q.speed Q.down) t)
    (Q' : (X.refresh (seg.keep t seg.positive.le le_rfl)).Quiet a bad)
    (same : ((X.refresh (seg.keep t seg.positive.le le_rfl)).net a bad).Input = (N).Input)
    (turn : X.Turning (Q.speed Q.down) t) :
    Q'.down.card < Q.down.card := by
  let Y := X.refresh (seg.keep t seg.positive.le le_rfl)
  obtain ⟨M,E,done,size,owner,selected,base,links⟩ := Q'.reindex _ same
  have eq : Q.rule.SameInputs M := by
    refine ⟨owner.symm,selected.symm,?_⟩
    rw [base]
    change X.raw (N) = Y.raw (Y.net a bad)
    funext p
    change (Y.net a bad).Input = (N).Input at same
    have m : (Y.net a bad).mate = (N).mate := rfl
    simp only [raw,Network.slope,same,m]
    rfl
  rw [← size]
  apply Finset.card_lt_card
  apply Dormant.shrink eq Q.done done
  · intro p q e neutral
    rw [links]
    apply X.keep_neutral _ e
    rw [Q.speed_rate,Q.speed_rate]
    exact neutral
  obtain ⟨v,i,j,h,_,gain⟩ := turn
  rw [Q.speed_rate,Q.speed_rate] at gain
  exact ⟨(v,i),(v,j),by rw [links]; exact ⟨rfl,h⟩,gain⟩

theorem drop {t : ℝ} (seg : X.LiveSegment (Q.speed Q.down) t)
    (Q' : (X.refresh (seg.keep t seg.positive.le le_rfl)).Quiet a bad) :
    Q'.rank < Q.rank := by
  let Y := X.refresh (seg.keep t seg.positive.le le_rfl)
  have no : ¬ X.Vanishing (Q.speed Q.down) t := by
    rintro ⟨p,⟨g,hg,hp⟩,neg,z⟩
    obtain ⟨r,⟨hr,yes⟩,_⟩ := X.now.single g hg
    have root : (N).Root (.inr r) := Q'.free g hg p hp z r hr yes
    rw [Q.outer Q.down hg hp hr yes (.start root)] at neg
    exact (by norm_num : ¬ (1 : ℝ) < 0) neg
  have sub : missing Y a bad ⊆ missing X a bad := by
    intro z h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mt (X.keep_inputs (seg.keep t seg.positive.le le_rfl) (Q.tracks Q.down) z)
        (Finset.mem_filter.mp h).2⟩
  by_cases eq : missing Y a bad = missing X a bad
  · have same : (Y.net a bad).Input = (N).Input := by
      funext z
      apply propext
      have e : z ∈ missing Y a bad ↔ z ∈ missing X a bad := by rw [eq]
      simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and,not_iff_not] using e
    have h := Q.shrink_down seg Q' same (seg.event.resolve_left no)
    change (missing Y a bad).card * (n*m+1) + Q'.down.card < _
    rw [eq,rank]
    exact Nat.add_lt_add_left h _
  have lt := Finset.card_lt_card (show missing Y a bad ⊂ missing X a bad from
    ⟨sub,fun h => eq (Finset.Subset.antisymm sub h)⟩)
  have mul := Nat.mul_le_mul_right (n*m+1) (show (missing Y a bad).card + 1 ≤ _ from lt)
  rw [Nat.add_mul,one_mul] at mul
  have := Q'.down_le
  change (missing Y a bad).card * (n*m+1) + Q'.down.card < _
  rw [rank]
  omega

theorem advance (feas : Feasible W D Z) :
    ∃ d t, ∃ seg : X.LiveSegment d t,
      ∀ Q' : (X.refresh (seg.keep t seg.positive.le le_rfl)).Quiet a bad, Q'.rank < Q.rank := by
  obtain ⟨t,seg⟩ := X.first_live_event (Q.direction Q.down Q.done) feas
  exact ⟨_,t,seg,Q.drop seg⟩

end Quiet

end
end TriangleFree.Search.Position

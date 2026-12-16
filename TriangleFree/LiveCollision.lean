-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePivot
public import TriangleFree.LiveRoot

@[expose] public section

/-!
Repeatedly peel the stem of a return at fixed prices. Minimize its
length over maximizing assignments with the same target wires and
the same bits on both ends of those wires. A same-end return at a
minimum can only start with a turn to a free port, in which case
we eliminate the root outright.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a))

private def candidate (k : ℕ) : Prop :=
  ∃ A c, ∃ (act : Active X.L X.S X.G X.p A c),
    (∀ z, (X.net a bad).Target z → directions A c z = X.bits z) ∧
    ∃ b t, ∃ (fault : directions A c b ≠ directions A c (X.L.mate b)),
      (∀ z, ((X.refresh act).net b fault).Target z ↔ (X.net a bad).Target z) ∧
      (t = b ∨ t = X.L.mate b) ∧
      Leg X.L.mate (fun z => directions A c z = directions A c (X.L.mate z))
        (X.refresh act).turn b t k

private theorem candidate_of_collision (hit : (X.net a bad).Collision) :
    ∃ k, X.candidate a bad k := by
  obtain ⟨p,t,k,b,endpt,root,leg⟩ := hit.return_walk
  refine ⟨k,X.A,X.c,X.now,fun _ _ => rfl,p,t,b,?_,endpt,leg⟩
  intro z
  change _ ∧ ¬(z = p ∨ z = X.L.mate p) ↔ _ ∧ ¬(z = a ∨ z = X.L.mate a)
  change p = a ∨ p = X.L.mate a at root
  rcases root with rfl | rfl
  · rfl
  rw [X.L.mate_inv a,or_comm]
  rfl

private theorem at_minimum {k : ℕ} (least : ∀ l, X.candidate a bad l → k ≤ l)
    {A c} (act : Active X.L X.S X.G X.p A c)
    (frozen : ∀ z, (X.net a bad).Target z → directions A c z = X.bits z)
    (b) (fault : directions A c b ≠ directions A c (X.L.mate b))
    (others : ∀ z, ((X.refresh act).net b fault).Target z ↔ (X.net a bad).Target z)
    (leg : Leg X.L.mate (fun z => directions A c z = directions A c (X.L.mate z))
      (X.refresh act).turn b b k) :
    ∃ A' c', Active X.L X.S X.G X.p A' c' ∧
      (∀ z, (X.net a bad).Target z → directions A' c' z = X.bits z) ∧
      (∀ z, directions A' c' z ≠ directions A' c' (X.L.mate z) ↔ (X.net a bad).Target z) := by
  cases leg with
  | last e => exact (X.L.turn_ne (directions A c) (R := Link X.S X.current A)
      (fun _ _ => Link.ne) _ _ e rfl).elim
  | @cons _ q _ l e good tail =>
    obtain ⟨A',c',act',chg,keep,pivot⟩ := (X.refresh act).live_pivot e
    have same (z) (hz : (X.net a bad).Target z) : directions A' c' z = X.bits z := by
      obtain ⟨hz',off⟩ := (others z).mpr hz
      exact (chg.fixed_target good hz' off).trans (frozen z hz)
    by_cases fix : X.L.mate q = q
    · exact ⟨A',c',act',same,fun z => (chg.free X.L.mate_inv fault good fix z).trans (others z)⟩
    have new := chg.renewed X.L.mate_inv fault good fix
    have targets (z) : ((X.refresh act').net (X.L.mate q) new).Target z ↔
        (X.net a bad).Target z :=
      (chg.targets X.L.mate_inv fault good z).trans (others z)
    have minimal (j) (w : Leg X.L.mate
        (fun z => directions A c z = directions A c (X.L.mate z)) (X.refresh act).turn b b j) :
        l + 1 ≤ j :=
      least j ⟨A,c,act,frozen,b,b,fault,others,.inl rfl,w⟩
    obtain ⟨j,t,le,last,w⟩ := (Leg.shorten (R' := (X.refresh act').turn)
      (ok' := fun z => directions A' c' z = directions A' c' (X.L.mate z))
      X.L.mate_inv (X.L.turn_symm _ (fun _ _ => Link.symm)) e keep pivot
      (chg.keep X.L.mate_inv fault good) tail (show 0 < 1 by omega)
      (fun _ _ f => .cons e good f) minimal).resolve_left fix
    have ends : t = X.L.mate q ∨ t = X.L.mate (X.L.mate q) := by
      rw [X.L.mate_inv q]
      exact last.symm
    exact (Nat.not_succ_le_self l ((least j
      ⟨A',c',act',same,_,t,new,targets,ends,w⟩).trans le)).elim

/-- A collision at arbitrary active centers yields a closed return or
a strict reduction of the fault set. No minimum-disagreement assumption
is needed. The two bits of each target are individually preserved. -/
theorem live_collision (hit : (X.net a bad).Collision) :
    ∃ A c, ∃ (act : Active X.L X.S X.G X.p A c),
      (∀ z, (X.net a bad).Target z → directions A c z = X.bits z) ∧
      ((∀ z, directions A c z ≠ directions A c (X.L.mate z) ↔ (X.net a bad).Target z) ∨
      ∃ b, ∃ (fault : directions A c b ≠ directions A c (X.L.mate b)), ∃ k,
        (∀ z, ((X.refresh act).net b fault).Target z ↔ (X.net a bad).Target z) ∧
        Leg X.L.mate (fun z => directions A c z = directions A c (X.L.mate z))
          (X.refresh act).turn b (X.L.mate b) k) := by
  classical
  have ex := X.candidate_of_collision a bad hit
  obtain ⟨A,c,act,same,b,t,fault,others,ends,leg⟩ := Nat.find_spec ex
  rcases ends with he | he <;> subst t
  · obtain ⟨A',c',act',frozen,exactly⟩ := X.at_minimum a bad
      (fun _ e => Nat.find_min' ex e) act same b fault others leg
    exact ⟨A',c',act',frozen,.inl exactly⟩
  exact ⟨A,c,act,same,.inr ⟨b,fault,_,others,leg⟩⟩


/-- The only disagreement removed by contracting a return is the
one at its first wire. -/
theorem Step.off_iff {k : ℕ} {Y : Position W D K} {T : X.L.Round k} {r : Port n m}
    (step : X.Step T Y r) (first : T.C.left ⟨0,step.pos⟩ = a)
    {z} (hz : X.bits z ≠ X.bits (X.L.mate z)) :
    T.off z ↔ ¬ (z = a ∨ z = X.L.mate a) := by
  constructor
  · intro off
    rintro (eq | eq)
    · exact (off _).1 (eq.trans first.symm)
    have h := (T.off_mate z).mpr off
    exact (h _).1 (by rw [eq,X.L.mate_inv]; exact first.symm)
  intro other i
  have right (j : Fin k) (fault : X.bits (T.C.right j) ≠ X.bits (X.L.mate (T.C.right j))) :
      X.L.mate (T.C.right j) = a := by
    have last := (step.allowed.last j).mp fault
    rw [T.C.wire,show CycleOdd.next j = ⟨0,step.pos⟩ by
      unfold CycleOdd.next
      split
      · omega
      rfl,first]
  constructor
  · intro eq
    obtain ⟨j,rfl⟩ := CycleOdd.next_surjective _ i
    rw [← T.C.wire] at eq
    apply other
    left
    refine eq.trans (right j ?_)
    rw [eq,X.L.mate_inv] at hz
    exact hz.symm
  intro eq
  apply other
  right
  refine eq.trans ?_
  have h := right i (eq ▸ hz)
  rw [← h,X.L.mate_inv]

theorem Step.targets_iff {k : ℕ} {Y : Position W D K} {T : X.L.Round k} {r : Port n m}
    (step : X.Step T Y r) (first : T.C.left ⟨0,step.pos⟩ = a)
    (others : ∀ p : Port n m, X.L.marked p → ¬ (X.net a bad).Target (.inl p))
    (p : Port n m) :
    (Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 ↔ (X.net a bad).Target (.inl p)) ∧
    ((X.net a bad).Target (.inl p) → Y.A p.1 p.2 = X.A p.1 p.2) := by
  rw [step.ordinary]
  by_cases mark : X.L.marked p
  · have no := others p mark
    simp [X.L.marked_fixed mark, no]
  have wire : X.L.mate (.inl p) = .inl (X.L.wire p) := by simp [Layout.mate,mark]
  have eq : X.A p.1 p.2 ≠ X.A (X.L.wire p).1 (X.L.wire p).2 ↔
      X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)) := by rw [wire]; rfl
  rw [eq]
  have away (h : (X.net a bad).Target (.inl p)) : T.away p :=
    (step.off_iff X a first h.1).mpr h.2
  constructor
  · exact ⟨fun h => ⟨h.2,(step.off_iff X a first h.2).mp h.1⟩,fun h => ⟨away h,h.1⟩⟩
  intro h
  rw [step.assignment]
  exact T.project_outside X.A X.A p (away h)

/-- Contract at a positive position after peeling the stem. The new
ordinary faults are precisely the old targets, with the old bits.
The alternative is a free port resolving the root at fixed prices. -/
theorem live_collision_exact (hit : (X.net a bad).Collision) (pos : X.Positive)
    (wit : X.Witnessed) (others : ∀ p : Port n m, X.L.marked p → ¬ (X.net a bad).Target (.inl p)) :
    ∃ A c, ∃ (act : Active X.L X.S X.G X.p A c),
      (∀ z, (X.net a bad).Target z → directions A c z = X.bits z) ∧
      ((∀ z, directions A c z ≠ directions A c (X.L.mate z) ↔ (X.net a bad).Target z) ∨
      ∃ (j : ℕ) (T : X.L.Round j) (r : Port n m) (Y : Position W D K),
        (X.refresh act).Step T Y r ∧ Y.Fresh ∧ Y.Witnessed ∧
        ∀ p : Port n m,
          (Y.A p.1 p.2 ≠ Y.A (Y.L.wire p).1 (Y.L.wire p).2 ↔ (X.net a bad).Target (.inl p)) ∧
          ((X.net a bad).Target (.inl p) → Y.A p.1 p.2 = X.A p.1 p.2)) := by
  obtain ⟨A,c,act,frozen,free | ⟨b,fault,k,targets,leg⟩⟩ := X.live_collision a bad hit
  · exact ⟨A,c,act,frozen,.inl free⟩
  let Z := X.refresh act
  have plain (p) (hp : Z.L.marked p) : ¬ (Z.net b fault).Target (.inl p) :=
    mt (targets _).mp (others p hp)
  have agree (p) (hp : Z.L.marked p) (e : Sum.inl p ≠ b) (e' : Sum.inl p ≠ Z.L.mate b) :
      Z.A p.1 p.2 = Z.c p := by
    by_contra h
    apply plain p hp
    refine ⟨?_,not_or.mpr ⟨e,e'⟩⟩
    change Z.bits (.inl p) ≠ Z.bits (Z.L.mate (.inl p))
    rw [Layout.mate,ite_eq_left hp]
    exact h
  obtain ⟨j,T,h,first,allMarks⟩ := Z.contract_return pos fault agree leg
  obtain ⟨r,hr⟩ := T.fresh_nonempty h
  obtain ⟨Y,step,fresh⟩ := allMarks r hr
  refine ⟨A,c,act,frozen,.inr ⟨j,T,r,Y,step,fresh,step.witnessed wit,?_⟩⟩
  intro p
  obtain ⟨iffOld,kept⟩ := step.targets_iff Z b fault first plain p
  exact ⟨iffOld.trans (targets _),fun ht => (kept ((targets _).mpr ht)).trans (frozen _ ht)⟩

theorem live_collision_contract (hit : (X.net a bad).Collision) (pos : X.Positive)
    (wit : X.Witnessed) (others : ∀ p : Port n m, X.L.marked p → ¬ (X.net a bad).Target (.inl p)) :
    ∃ A c, ∃ (act : Active X.L X.S X.G X.p A c),
      (∀ z, (X.net a bad).Target z → directions A c z = X.bits z) ∧
      ((∀ z, directions A c z ≠ directions A c (X.L.mate z) ↔ (X.net a bad).Target z) ∨
      ∃ (j : ℕ) (T : X.L.Round j) (r : Port n m) (Y : Position W D K),
        (X.refresh act).Step T Y r ∧ Y.Fresh ∧ Y.Witnessed) := by
  obtain ⟨A,c,act,kept,rest⟩ := X.live_collision_exact a bad hit pos wit others
  refine ⟨A,c,act,kept,rest.imp_right ?_⟩
  rintro ⟨j,T,r,Y,step,fresh,witness,_⟩
  exact ⟨j,T,r,Y,step,fresh,witness⟩

end TriangleFree.Search.Position

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveBase
public import TriangleFree.LiveCollision
public import TriangleFree.FreshTurn
public import TriangleFree.Resume

@[expose] public section

/-!
Entering and repeating the search on a layout with centers.
After a collision the newly contracted system again has a valid
search root. Each target remains an ordinary wire with both of its
original bits, even when the stem of the collision was nonempty.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {r : Port n m}

theorem Ordinary.ready (ord : X.Ordinary) (wit : X.Witnessed) :
    ∃ a : Port n m ⊕ Port n m, ∃ bad, X.Ready a bad := by
  obtain ⟨pos,agree,p,diff⟩ := ord
  have off : ¬ X.L.marked p := fun hp => diff (by rw [X.L.marked_fixed hp])
  have fault : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)) := by
    rw [Layout.mate,ite_eq_right off]
    exact diff
  exact ⟨_,fault,wit,fun q h ne => (ne (agree q h)).elim,
    fun g hg q h eq => ((pos q ⟨g,hg,h⟩).ne' eq).elim⟩

theorem Fresh.ready_at (fresh : X.Fresh) (wit : X.Witnessed) (mark : X.L.marked r)
    (fault : X.bits (.inl r) ≠ X.bits (X.L.mate (.inl r))) :
    X.Ready (.inl r) fault := by
  obtain ⟨g,hg,zero,other⟩ := fresh
  have diff : X.A r.1 r.2 ≠ X.c r := by
    rw [X.real_mate mark] at fault
    exact fault
  have hr : r ∈ g := by_contra fun h => diff (other r mark h).2
  have yes : X.c r = true := by simpa [(zero r hr).2] using diff
  refine ⟨wit,?_,?_⟩
  · intro p hp ne
    have mem : p ∈ g := by_contra fun h => ne (other p hp h).2
    have on : X.c p = true := by simpa [(zero p mem).2] using ne
    exact ⟨.inl (congrArg Sum.inl ((X.now.single g hg).unique ⟨mem,on⟩ ⟨hr,yes⟩)),on⟩
  intro j hj p hp eq q hq on
  have mem : p ∈ g := by_contra fun h => (other p ⟨j,hj,hp⟩ h).1.ne' eq
  have same : j = g := by
    by_contra ne
    exact Finset.disjoint_left.mp (X.L.apart _ hj _ hg ne) hp mem
  have qr := (X.now.single g hg).unique ⟨same ▸ hq,on⟩ ⟨hr,yes⟩
  right
  change Sum.inr q = X.L.mate (.inl r)
  rw [qr,X.real_mate mark]

theorem Fresh.ready (fresh : X.Fresh) (wit : X.Witnessed) :
    ∃ a : Port n m ⊕ Port n m, ∃ bad, X.Ready a bad := by
  obtain ⟨g,hg,zero,_⟩ := id fresh
  obtain ⟨p,⟨hp,on⟩,_⟩ := X.now.single g hg
  have mark : X.L.marked p := ⟨g,hg,hp⟩
  have fault : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)) := by
    rw [X.real_mate mark]
    change X.A p.1 p.2 ≠ X.c p
    simp [(zero p hp).2,on]
  exact ⟨_,fault,fresh.ready_at wit mark fault⟩

theorem Step.ready {T : X.L.Round k} (step : X.Step T Y r) (pos : X.Positive)
    (wit : Y.Witnessed) : Y.Ready (.inl r) step.fresh_bad :=
  (step.fresh pos).ready_at wit (step.fresh_mark step.root) step.fresh_bad

theorem Resumed.ready (res : X.Resumed) : ∃ a : Port n m ⊕ Port n m, ∃ bad, X.Ready a bad := by
  rcases res with ⟨wit,⟨ord,_⟩ | ⟨fresh,_⟩⟩
  · exact ord.ready wit
  exact fresh.ready wit

namespace Ready
variable (ready : X.Ready a bad)
include ready

theorem others (p : Port n m) (hp : X.L.marked p) : ¬ (X.net a bad).Target (.inl p) := by
  rintro ⟨fault,off⟩
  exact off (ready.faulty p hp (mt (X.real_ok (bad := bad) hp).mpr fault)).1

theorem no_copy (p : Port n m) : ¬ (X.net a bad).Target (.inr p) := by
  rintro ⟨fault,off⟩
  by_cases hp : X.L.marked p
  · have eq : (X.net a bad).mate (.inr p) = .inl p := X.copy_mate hp
    apply ready.others p hp
    rw [← eq,Network.Target,Network.paired,Network.root_mate]
    exact ⟨fault,off⟩
  apply fault
  change X.bits (.inr p) = X.bits (X.L.mate (.inr p))
  rw [Layout.mate,ite_eq_right hp]

theorem center_targets (mark : X.L.marked r) (root : (X.net a bad).Root (.inl r))
    (p : Port n m) : (X.net a bad).Target (.inl p) ↔
      X.A p.1 p.2 ≠ X.A (X.L.wire p).1 (X.L.wire p).2 := by
  by_cases hp : X.L.marked p
  · simp [ready.others p hp,X.L.marked_fixed hp]
  have no : ¬ (X.net a bad).Root (.inl p) := by
    change Sum.inl r = a ∨ Sum.inl r = X.L.mate a at root
    change ¬ (Sum.inl p = a ∨ Sum.inl p = X.L.mate a)
    have ne : p ≠ r := fun eq => hp (eq.symm ▸ mark)
    rcases root with eq | eq
    · simp [← eq,X.real_mate mark,ne]
    have h : X.L.mate (.inl r) = a := by rw [eq,X.L.mate_inv]
    rw [← eq,← h,X.real_mate mark]
    simp [ne]
  rw [Network.Target,and_iff_left no]
  change X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)) ↔ _
  rw [Layout.mate,ite_eq_right hp]
  rfl

/-- At positive prices a collision either leaves precisely the targets
or gives a new ready state with exactly the same targets and bits. -/
theorem collision (hit : (X.net a bad).Collision) (pos : X.Positive) :
    ∃ A c, ∃ (act : Active X.L X.S X.G X.p A c),
      (∀ z, (X.net a bad).Target z → directions A c z = X.bits z) ∧
      ((∀ z, directions A c z ≠ directions A c (X.L.mate z) ↔ (X.net a bad).Target z) ∨
      ∃ (j : ℕ) (T : X.L.Round j) (r : Port n m) (Y : Position W D K),
        ∃ step : (X.refresh act).Step T Y r,
          Y.Fresh ∧ Y.Ready (.inl r) step.fresh_bad ∧
          ∀ z, ((Y.net (.inl r) step.fresh_bad).Target z ↔ (X.net a bad).Target z) ∧
            ((X.net a bad).Target z → Y.bits z = X.bits z)) := by
  obtain ⟨A,c,act,kept,rest⟩ := X.live_collision_exact a bad hit pos ready.witnesses ready.others
  refine ⟨A,c,act,kept,rest.imp_right ?_⟩
  rintro ⟨j,T,r,Y,step,fresh,wit,fixed⟩
  have new := step.ready pos wit
  refine ⟨j,T,r,Y,step,fresh,new,?_⟩
  rintro (p | p)
  · exact ⟨(new.center_targets (step.fresh_mark step.root) (.inl rfl) p).trans (fixed p).1,
      (fixed p).2⟩
  exact ⟨iff_of_false (new.no_copy p) (ready.no_copy p),fun h => (ready.no_copy p h).elim⟩

end Ready
end TriangleFree.Search.Position

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTopPath
public import TriangleFree.LiveHistory

@[expose] public section

/-!
Expose the latest actual insertion. Its predecessor belongs to the
same paid history. A suffix may contain both switches and price moves.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U P : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}

theorem PaidPath.latest (h : P.PaidPath V) :
    P.Suffix V ∨ ∃ (X Y : Position W D K) (j : ℕ) (T : X.L.Round j) (r : Port n m),
      P.PaidPath X ∧ X.Step T Y r ∧ Y.Suffix V := by
  induction h with
  | start => exact .inl (.start _)
  | switch _ act ih =>
    rcases ih with empty | ⟨X,Y,j,T,r,old,step,s⟩
    · exact .inl (empty.switch act)
    exact .inr ⟨X,Y,j,T,r,old,step,s.switch act⟩
  | move prev tr _ ih =>
    rcases ih with empty | ⟨X,Y,j,T,r,old,step,s⟩
    · exact .inl (empty.move prev.positive tr)
    exact .inr ⟨X,Y,j,T,r,old,step,s.move prev.positive tr⟩
  | insert old step tr _ => exact .inr ⟨_,_,_,_,_,old,step,tr.suffix⟩

/-- A zero charge after a guided price step cannot carry the root.
The current real words agree with its singleton at every mark. -/
theorem Guided.agree_zero (walk : Y.Guided b V k) (hk : k ≠ 0)
    {g : Finset (Port n m)} (hg : g ∈ V.L.groups)
    {p : Port n m} (hp : p ∈ g) (zero : V.p p = 0) :
    ∀ z ∈ g, V.A z.1 z.2 = V.c z := by
  cases walk with
  | start => contradiction
  | @extend Z i hz t _ _ Q seg =>
    have down := seg.zero_only_down p ⟨_,hg,hp⟩ t seg.positive zero
    intro z h
    change Z.A z.1 z.2 = Z.c z
    by_contra ne
    obtain ⟨root,sel⟩ := Q.faulty z ⟨_,hg,h⟩ ne
    have right := ((Z.net b hz).root_mate _).mpr root
    have mate : (Z.net b hz).mate (.inl z) = .inr z := Z.real_mate ⟨_,hg,h⟩
    rw [mate] at right
    rw [Q.outer Q.down hg hp h sel (.start right)] at down
    exact (by norm_num : ¬ (1 : ℝ) < 0) down

theorem Stopped.latest (stop : P.Stopped X a bad V) (blank : P.L.groups = ∅) :
    ∃ (B C : Position W D K) (j : ℕ) (T : B.L.Round j) (r : Port n m)
      (Y : Position W D K) (b : Port n m ⊕ Port n m) (l : ℕ),
      P.PaidPath B ∧ B.Step T C r ∧ C.Suffix Y ∧ (Y.Positive ∨ Y = C) ∧
        Y.Guided b V l ∧ l ≠ 0 := by
  obtain ⟨expired,Y,b,_,_,_,l,pending,_,guided,last⟩ := stop
  have ne : l ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := last
    omega
  rcases pending with paid | ⟨B,j,T,r,old,step,_⟩
  · rcases paid.latest with empty | ⟨B,C,j,T,r,old,step,s⟩
    · obtain ⟨g,hg,_⟩ := expired.zero
      rw [guided.trace.layout,empty.layout,blank] at hg
      exact (Finset.notMem_empty _ hg).elim
    exact ⟨B,C,j,T,r,Y,b,l,old,step,s,.inl paid.positive,guided,ne⟩
  exact ⟨B,Y,j,T,r,Y,b,l,old,step,.start _,.inr rfl,guided,ne⟩

end TriangleFree.Search.Position

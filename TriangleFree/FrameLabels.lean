-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePorts
public import TriangleFree.InstallBits

@[expose] public section

/-!
A live real port either retains its label or represents the left
argument of a new parity site. The label reads the corresponding
coordinate on every projected word, including at a repeated gate.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {H : Family n m} {L : Layout (Port n m)}
    {f : MapAt n m} (T : L.Round k) (E : Frame W H L f)
    (b : Port n m ⊕ Port n m → Bool) (pos : 0 < k)

theorem live_cases (p : Port n m) (hp : (T.next pos).live p) :
    (T.away p ∧ L.live p) ∨ ∃ i, T.C.left i = .inl p := by
  rcases ((T.next pos).live_iff p).mp hp with ⟨g,hg,hp⟩ | ne
  · rcases (T.mem_next pos).mp hg with rfl | old
    · obtain ⟨i,hi⟩ := T.mem_fresh.mp hp
      cases h : T.visit i with
      | none =>
        obtain ⟨u,_,hl,_⟩ := T.real i h
        rw [T.group_real hl,Finset.mem_singleton] at hi
        exact .inr ⟨i,hi.symm ▸ hl⟩
      | some g =>
        rw [T.group_center h,Finset.mem_filter] at hi
        exact .inl ⟨hi.2,L.live_mark (T.center i _ h).1 hi.1⟩
    exact .inl ⟨T.untouched_away old hp,L.live_mark (T.mem_untouched.mp old).1 hp⟩
  have off : T.away p := by_contra fun h => ne (ite_eq_right h)
  exact .inl ⟨off,(L.live_iff p).mpr (.inr fun e => ne ((ite_eq_left off).trans e))⟩

theorem renew_gate (_gate : T.AtGates) (p : Port n m) (hp : (T.next pos).live p) :
    (T.renew E.lab b p).1 = p.1 := by
  rcases T.live_cases pos p hp with ⟨off,old⟩ | ⟨i,hl⟩
  · rw [T.renew_away E.lab b off]
    exact E.gate p old
  rw [T.renew_left E.lab b hl,merged,hl]
  exact E.gate p (T.live_left hl)

theorem renew_reads (gate : T.AtGates) (A : Assignment n m)
    (bits : ∀ p : Port n m, b (.inl p) = A p.1 p.2)
    (p : Port n m) (hp : (T.next pos).live p) (X : Word m) :
    result (T.renew E.lab b p) X = if T.mapped A f p.1 X p.2 then 1 else 0 := by
  let Y : Assignment n m := fun v => f v X
  change _ = if T.project A Y p.1 p.2 then 1 else 0
  rcases T.live_cases pos p hp with ⟨off,old⟩ | ⟨i,hl⟩
  · rw [T.renew_away E.lab b off,T.project_outside A Y p off]
    exact E.reads p old X
  obtain ⟨_,q,_,hr⟩ := T.real i (T.is_real hl)
  have pl := T.live_left hl
  have qr := T.live_right hr
  have same := (E.gate p pl).trans ((gate i p q hl hr).trans (E.gate q qr).symm)
  have ne : E.lab p ≠ E.lab q := fun e => T.C.separate i i
    (by rw [hl,hr,E.inj p q pl qr e])
  have dj := E.hist.valid.2.separate _ (E.mem p pl) _ (E.mem q qr) ne same
  rw [T.renew_left E.lab b hl,merged,hl,hr,(T.project_pair A gate Y i hl hr).1]
  have join := join_read same dj (ref b (.inl p) + ref b (.inl q)) (fun _ => X)
  simp only [readTest, E.reads p pl X,E.reads q qr X,ref,bits] at join
  simp only [label, Sum.elim_inl,ref,bits,join,Y]
  exact (by decide : ∀ x y u v : Bool,
    ((if x then (1 : ZMod 2) else 0) + (if y then 1 else 0)) +
    ((if u then 1 else 0) + (if v then 1 else 0)) =
    if xor (xor u v) (xor x y) then 1 else 0) _ _ _ _

theorem renew_paired (Y : Assignment n m) (agree : Agrees W Y) (p : Port n m) :
    readTest Y (T.renew E.lab b p) =
      readTest Y (T.renew E.lab b ((T.next pos).wire p)) := by
  by_cases off : T.away p
  · have eq : (T.next pos).wire p = L.wire p := ite_eq_left off
    rw [eq,T.renew_away E.lab b off,T.renew_away E.lab b ((T.away_wire p).mpr off)]
    exact E.paired Y agree p
  have eq : (T.next pos).wire p = p := ite_eq_right off
  rw [eq]

end TriangleFree.Search.Layout.Round

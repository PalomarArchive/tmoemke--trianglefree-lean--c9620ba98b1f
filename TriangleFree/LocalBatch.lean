-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalStrip
public import TriangleFree.LocalFresh

@[expose] public section

/-!
Expose all zero fees simultaneously. Removing a zero-fee output
preserves the unprojected score, and only exposes children of
strictly positive fee. Thus the remaining zero-fee slots are exactly
the old ones minus that output. The removed keys together with the
old projection determine the resulting projection, and conversely.
-/
namespace TriangleFree.Search.Position.LocalShape
open GateTrack

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ} {f : Word m → Word m}
    {t : GateTrack m} {a : Prices ℝ m}

private theorem back_refs {s : ParitySite m} {p : GateKey m}
    (refs : (t.push s p).Refs S F) : t.Refs S F := by
  intro i q z h b
  obtain ⟨U,hu,hz,eq⟩ := refs _ q _ (.inr ⟨i,z,h,rfl,rfl⟩) b
  refine ⟨U,hu,?_,eq⟩
  unfold extend at hz
  split at hz
  · exact hz.1
  exact hz

private theorem restore_eq (s : ParitySite m) {U V : Word m}
    (proj : s.project U = s.project V) (eq : U s.i = V s.i) : U = V := by
  funext k
  by_cases e : k = s.i
  · exact e.symm ▸ eq
  by_cases d : k = s.j
  · subst k
    have h := congrFun proj s.i
    rw [s.mark,s.mark,eq] at h
    exact (by decide : ∀ a b c d : Bool, xor a (xor b c) = xor a (xor b d) → c = d)
      _ _ _ _ h
  simpa only [s.outside _ e d] using congrFun proj k

private theorem strip_same {s : ParitySite m} {J : Finset (GateKey m)}
    {U V : Word m} :
    (f U = f V ∧ GateSame J U V) ↔
      (s.project (f U) = s.project (f V) ∧ GateSame (insert (key f s) J) U V) := by
  constructor
  · rintro ⟨eq,same⟩
    refine ⟨congrArg s.project eq,?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | old
    · exact ⟨congrFun eq _,congrFun (congrArg s.project eq) _⟩
    exact same p old
  rintro ⟨eq,same⟩
  exact ⟨restore_eq s eq (same _ (Finset.mem_insert_self _ _)).1,
    fun p hp => same p (Finset.mem_insert_of_mem hp)⟩

private theorem batch_aux (default : Fin m) (H : Finset (Fin m))
    (shape : LocalShape S F f t a) (refs : t.Refs S F)
    (nn : ∀ i, t.atSlot i → 0 ≤ a i)
    (zeros : ∀ i, i ∈ H ↔ t.atSlot i ∧ a i = 0) :
    ∃ (g : Word m → Word m) (u : GateTrack m) (b : Prices ℝ m)
      (J : Finset (GateKey m)) (idx : GateKey m → Fin m),
      LocalShape S F g u b ∧ u.Live b ∧ u.Refs S F ∧ (H.Nonempty → J.Nonempty) ∧
      Set.InjOn idx ↑J ∧
      (∀ p ∈ J, t.atSlot (idx p) ∧ a (idx p) = 0 ∧ (∃ z, t (idx p) p z) ∧
        ∀ U, p.2 U = f U (idx p)) ∧
      (∀ p, t.Has p → p ∈ J ∨ u.Has p) ∧
      ∀ U V, g U = g V ↔ f U = f V ∧ GateSame J U V := by
  classical
  induction H using Finset.induction_on generalizing f t a with
  | empty =>
    refine ⟨f,t,a,∅,fun _ => default,shape,?_,refs,by simp,by simp,by simp,
      fun _ h => .inr h,?_⟩
    · intro i live
      exact lt_of_le_of_ne (nn i live) (fun e => Finset.notMem_empty i
        ((zeros i).mpr ⟨live,e.symm⟩))
    simp [GateSame]
  | @insert i H hi ih =>
    obtain ⟨active,fee⟩ := (zeros i).mp (Finset.mem_insert_self i H)
    obtain ⟨g,u,b,s,rfl,rfl,rfl,prev,_,stay,paid⟩ := shape.strip i active
    simp only [fee,zero_mul,sub_zero] at prev
    have next (j) (hj : u.atSlot j) : 0 ≤ b j := by
      by_cases hit : j = s.i ∨ j = s.j
      · exact (paid j hj hit).le
      rw [stay j hj (not_or.mp hit)]
      exact nn j (slot_push.mpr (.inr ⟨hj,not_or.mp hit⟩))
    have less (j) : j ∈ H ↔ u.atSlot j ∧ b j = 0 := by
      constructor
      · intro hj
        have ne : j ≠ s.i := fun e => hi (e ▸ hj)
        obtain ⟨active,zero⟩ := (zeros j).mp (Finset.mem_insert_of_mem hj)
        obtain ⟨mem,off⟩ := (slot_push.mp active).resolve_left ne
        exact ⟨mem,(stay j mem off).trans zero⟩
      rintro ⟨mem,zero⟩
      have off : Clear s j := not_or.mp (fun h => (paid j mem h).ne' zero)
      exact (Finset.mem_insert.mp ((zeros j).mpr
        ⟨slot_push.mpr (.inr ⟨mem,off⟩),(stay j mem off).symm.trans zero⟩)).resolve_left off.1
    obtain ⟨g',u',b',J,idx,done,live,after,_,inj,slot,cover,exactly⟩ :=
      ih prev (back_refs refs) next less
    let r := key g s
    have clear (p) (hp : p ∈ J) : Clear s (idx p) := by
      obtain ⟨mem,zero,_⟩ := slot p hp
      exact not_or.mp (fun h => (paid _ mem h).ne' zero)
    have fresh : r ∉ J := by
      intro hr
      obtain ⟨z,hz⟩ := (slot r hr).2.2.1
      exact prev.fresh s ⟨_,z,hz⟩
    let at' (p : GateKey m) := if p = r then s.i else idx p
    have old (p) (hp : p ∈ J) : at' p = idx p :=
      ite_eq_right (fun (e : p = r) => fresh (e ▸ hp))
    have new : at' r = s.i := ite_eq_left rfl
    refine ⟨g',u',b',insert r J,at',done,live,after,fun _ => Finset.insert_nonempty _ _,
      ?_,?_,?_,fun U V => (exactly U V).trans strip_same⟩
    · intro p hp q hq eq
      rcases Finset.mem_insert.mp hp with rfl | hp <;>
        rcases Finset.mem_insert.mp hq with rfl | hq
      · rfl
      · rw [new,old q hq] at eq
        exact ((clear q hq).1 eq.symm).elim
      · rw [old p hp,new] at eq
        exact ((clear p hp).1 eq).elim
      rw [old p hp,old q hq] at eq
      exact inj hp hq eq
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rw [new]
        exact ⟨active,fee,⟨_,.inl ⟨rfl,rfl,rfl⟩⟩,fun _ => rfl⟩
      rw [old p hp]
      obtain ⟨mem,zero,⟨z,hz⟩,same⟩ := slot p hp
      obtain ⟨x,y⟩ := clear p hp
      exact ⟨slot_push.mpr (.inr ⟨mem,x,y⟩),(stay _ mem ⟨x,y⟩).symm.trans zero,
        ⟨_,.inr ⟨_,_,hz,(ite_eq_right (not_or.mpr ⟨x,y⟩)).symm,rfl⟩⟩,
        fun U => (same U).trans (s.outside _ x y).symm⟩
    rintro p ⟨_,_,⟨_,eq,_⟩|⟨j,w,ok,_⟩⟩
    · exact .inl (Finset.mem_insert.mpr (.inl eq))
    exact (cover p ⟨j,w,ok⟩).imp_left Finset.mem_insert_of_mem

theorem batch (shape : LocalShape S F f t a) (refs : t.Refs S F)
    (nn : ∀ i, t.atSlot i → 0 ≤ a i) (someZero : ∃ i, t.atSlot i ∧ a i = 0) :
    ∃ (g : Word m → Word m) (u : GateTrack m) (b : Prices ℝ m)
      (J : Finset (GateKey m)) (idx : GateKey m → Fin m),
      LocalShape S F g u b ∧ u.Live b ∧ u.Refs S F ∧ J.Nonempty ∧ Set.InjOn idx ↑J ∧
      (∀ p ∈ J, t.atSlot (idx p) ∧ a (idx p) = 0 ∧ (∃ z, t (idx p) p z) ∧
        ∀ U, p.2 U = f U (idx p)) ∧
      (∀ p, t.Has p → p ∈ J ∨ u.Has p) ∧
      ∀ U V, g U = g V ↔ f U = f V ∧ GateSame J U V := by
  classical
  obtain ⟨i,hi⟩ := someZero
  let H := Finset.univ.filter fun j => t.atSlot j ∧ a j = 0
  have zeros (j) : j ∈ H ↔ t.atSlot j ∧ a j = 0 := by simp [H]
  obtain ⟨g,u,b,J,idx,prev,live,after,non,inj,slot,cover,same⟩ :=
    batch_aux i H shape refs nn zeros
  exact ⟨g,u,b,J,idx,prev,live,after,non ⟨i,(zeros i).mpr hi⟩,inj,slot,cover,same⟩

end TriangleFree.Search.Position.LocalShape

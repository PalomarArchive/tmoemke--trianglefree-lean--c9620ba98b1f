-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalState
public import TriangleFree.LocalFlex
public import TriangleFree.LocalAcross

@[expose] public section

/-!
Expose a nonempty batch of the actual visits in a paid history.
Among the newly exposed marks at most one has bit zero in the fixed
word. For that mark both orientations are realizable by terminal
maximizers with every previously exposed prescription fixed.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ}
    {f : Word m → Word m} {t : GateTrack m} {a : Prices ℝ m}
    {A : Word m} {π L : Finset (GateKey m)}

theorem GateState.advance (state : GateState S F f π L A)
    (top : MaxWord S F A) (pending : ∃ p ∈ π, p ∉ L) :
    ∃ E, L ⊂ E ∧ GateState S F f π E A ∧ ∀ i ∈ E, i ∉ L → i.2 A = false →
      (∀ j ∈ E, j ∉ L → j.2 A = false → j = i) ∧
      ∃ B, GateState S F f π E B ∧ MaxWord S F B ∧ f B = f A ∧
        GateSame L A B ∧ i.1 A ≠ i.1 B := by
  obtain ⟨G,g,u,b,shape,refs,pos,peak,covered,fixed,cost⟩ := state
  obtain ⟨p,hp,missing⟩ := pending
  obtain ⟨j,w,ok⟩ := covered p hp missing
  obtain ⟨K,c,moved,kept,best,diff,nn,zero,only⟩ :=
    shape.move_zero refs pos (fun _ _ h h' => h.flex h') peak ⟨j,p,w,ok⟩
  obtain ⟨h,v,d,J,idx,done,live,after,non,inj,slot,cover,same⟩ :=
    moved.batch kept nn zero
  have next (B) (opt : MaxWord S K B) : GateState S F f π (L ∪ J) B := by
    refine ⟨K,h,v,d,done,after,live,opt,?_,?_,?_⟩
    · intro q hq new
      obtain ⟨old,no⟩ := not_or.mp (mt Finset.mem_union.mpr new)
      exact (cover q (covered q hq old)).resolve_left no
    · intro U V
      rw [same,fixed,GateSame.both,and_assoc]
    intro U V eq
    have old := ((same _ _).mp eq).1
    linarith [diff U V old,cost U V old]
  have sub : L ⊂ L ∪ J := by
    refine ⟨Finset.subset_union_left,fun rev => ?_⟩
    obtain ⟨q,hq⟩ := non
    obtain ⟨z,hz⟩ := (slot q hq).2.2.1
    exact shape.unseen fixed ⟨_,z,hz⟩ (rev (Finset.mem_union.mpr (.inr hq)))
  refine ⟨L ∪ J,sub,next _ best,?_⟩
  intro i hi new off
  have here := (Finset.mem_union.mp hi).resolve_left new
  obtain ⟨active,fee,⟨z,path⟩,out⟩ := slot i here
  have low := (out A).symm.trans off
  constructor
  · intro l hl fresh bit
    have old := (Finset.mem_union.mp hl).resolve_left fresh
    obtain ⟨active',fee',_,out'⟩ := slot l old
    exact inj old here (only _ _ active' active fee' fee ((out' A).symm.trans bit) low)
  obtain ⟨B,hB,eq,_,opp⟩ := shape.flex refs pos _ _ _ path A peak low (!(i.1 A))
  have final := transfer_max peak hB top (show F A - G A = F B - G B by
    linarith [cost _ _ eq])
  have now := transfer_max peak hB best (diff _ _ eq.symm)
  obtain ⟨ext,prev⟩ := (fixed _ _).mp eq.symm
  exact ⟨B,next _ now,final,ext.symm,prev,by simp [opp]⟩

variable {n : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {v : Fin n}

theorem LocalShape.expose (shape : LocalShape (D v) (X.paid v) (X.B.f v) t a)
    (covered : ∀ p ∈ π, t.Has p) (pos : t.Live a) (refs : t.Refs (D v) (X.paid v)) :
    X.GateExposure v π := by
  refine ⟨fun L A => MaxWord (D v) (X.paid v) A ∧ GateState (D v) (X.paid v) (X.B.f v) π L A,
    fun _ top => ⟨top,shape.initial covered pos refs top⟩,?_,?_⟩
  · rintro L A B ⟨top,state⟩ other exterior same
    exact ⟨other,state.keep top other exterior same⟩
  rintro L A ⟨top,state⟩ _ pending
  obtain ⟨E,sub,stay,fresh⟩ := state.advance top pending
  refine ⟨E,sub,⟨top,stay⟩,fun i hi old off => ?_⟩
  obtain ⟨one,B,next,opt,eq,prev,opp⟩ := fresh i hi old off
  exact ⟨one,B,⟨opt,next⟩,opt,eq,prev,opp⟩

end TriangleFree.Search.Position

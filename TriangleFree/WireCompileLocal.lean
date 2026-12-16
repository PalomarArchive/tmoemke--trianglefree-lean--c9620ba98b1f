-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompileConsistent

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Charts
variable (D : P.Charts G M w)
variable [Nonempty P.I] {X : P.State} (hx : P.Valid X)
    (best : ∀ Y, P.Valid Y → P.score Y ≤ P.score X)
variable (v : P.I)

theorem at_domain :
    (D.uniform hx best).S (P.index v) = (P.cell v).S.image (pad (P.fits v)) := P.domain_index v

theorem at_price :
    (D.uniform hx best).F (P.index v) = (P.cell v).F ∘ trim (P.fits v) :=
  funext (P.table_index v)

theorem at_reference :
    (D.uniform hx best).A (P.index v) = pad (P.fits v) (X v) := P.encode_index X v

theorem at_credit (x : Transcript n m) :
    (D.uniform hx best).credit (P.index v) x = D.credit v x :=
  congrArg (fun i => D.credit i x) (P.index.symm_apply_apply v)

theorem at_signal (x : Transcript n m) (i : Fin (P.cell v).width) :
    (D.uniform hx best).signal (P.index v) x (P.index v,Fin.castLE (P.fits v) i) =
      D.signal v x ⟨v,i⟩ :=
  D.signal_port hx best v x ⟨v,i⟩

theorem at_zero (x : Transcript n m) (i : Fin P.arity) (h : (P.cell v).width ≤ i.val) :
    (D.uniform hx best).signal (P.index v) x (P.index v,i) = 0 :=
  D.signal_padding hx best _ _ (mt (P.port_iff v i).mp (not_lt.mpr h))

theorem at_live {a : Fin P.arity}
    (h : (D.uniform hx best).W.rev (P.index v,a) ≠ (P.index v,a)) :
    ∃ i : Fin (P.cell v).width, a = Fin.castLE (P.fits v) i ∧ P.mate ⟨v,i⟩ ≠ ⟨v,i⟩ := by
  have act : ∃ p, P.port p = (P.index v,a) := by
    by_contra miss
    exact h (P.rev_padding miss)
  let i : Fin (P.cell v).width := ⟨a.val,(P.port_iff v a).mp act⟩
  refine ⟨i,rfl,fun self => h ?_⟩
  change P.wires.rev (P.port ⟨v,i⟩) = P.port ⟨v,i⟩
  rw [P.rev_port,self]

theorem uniform_local (localData : D.Local X v) : (D.uniform hx best).Local (P.index v) := by
  cases localData with
  | two seen ok dom p score Y valid balanced size pays =>
    refine .two (D.sees_all hx best seen) (allow (P.fits v) ok) ?_ (stretch (P.fits v) p)
      ?_ (fun x => pad (P.fits v) (Y x)) ?_ ?_ ?_ ?_
    · intro Z
      rw [at_domain]
      exact two_padded _ dom Z
    · intro Z
      rw [at_price,Function.comp_apply,score,value_stretch]
    · intro x h
      rw [at_domain]
      exact mem_image_of_mem _ (valid x ((D.valid hx best v x).mp h))
    · intro x h
      rw [sum_trim (P.fits v) _ (D.at_zero hx best v x)]
      simp only [at_signal]
      exact balanced x ((D.valid hx best v x).mp h)
    · intro x h j
      rw [at_reference]
      by_cases good : j.val < (P.cell v).width
      · let i : Fin (P.cell v).width := ⟨j.val,good⟩
        have eq : j = Fin.castLE (P.fits v) i := rfl
        rw [eq,at_signal]
        simpa only [diff,pad_on] using size x ((D.valid hx best v x).mp h) i
      have off := le_of_not_gt good
      rw [D.at_zero hx best v x j off]
      simp only [diff,pad_off (P.fits v) _ j off,sub_self]
    · intro x h
      rw [at_price,at_reference,at_credit]
      simpa only [Function.comp_apply,trim_pad] using pays x ((D.valid hx best v x).mp h)
  | trails seen works =>
    refine .trails (D.sees_all hx best seen) ?_
    intro x h
    obtain ⟨j,I,f,g,sig,pay⟩ := works x ((D.valid hx best v x).mp h)
    refine ⟨j,I,Fin.castLE (P.fits v) ∘ f,Fin.castLE (P.fits v) ∘ g,?_,?_⟩
    · intro a
      by_cases good : a.val < (P.cell v).width
      · let i : Fin (P.cell v).width := ⟨a.val,good⟩
        have eq : a = Fin.castLE (P.fits v) i := rfl
        rw [eq,at_signal,net_on,sig]
      have off := le_of_not_gt good
      rw [D.at_zero hx best v x a off,net_off _ _ _ _ off,Int.cast_zero]
    · rw [at_domain,at_price,at_reference,at_credit]
      exact pays_pad _ _ _ _ pay
  | affine p b changes score seen pays =>
    refine .affine (stretch (P.fits v) p) b ?_ ?_ ?_ ?_
    · intro a b ne aa bb
      obtain ⟨i,rfl,hi⟩ := D.at_live hx best v aa
      obtain ⟨j,rfl,hj⟩ := D.at_live hx best v bb
      rw [at_domain,at_reference,pad_flip]
      exact mem_image_of_mem _ (changes i j (fun eq => ne (congrArg (Fin.castLE _) eq)) hi hj)
    · intro Y h
      rw [at_domain] at h
      obtain ⟨Z,hZ,rfl⟩ := mem_image.mp h
      rw [at_price,Function.comp_apply,value_stretch,trim_pad,score _ hZ]
    · intro a nz
      have good : a.val < (P.cell v).width := by
        by_contra miss
        exact nz (stretch_off _ _ (le_of_not_gt miss))
      let i : Fin (P.cell v).width := ⟨a.val,good⟩
      exact (D.see_port hx best v ⟨v,i⟩).mpr (seen i (by rw [← stretch_on (P.fits v) p i]; exact nz))
    · intro x h
      rw [at_reference,at_credit,sum_trim (P.fits v) _ (fun j hj => by
        rw [stretch_off (P.fits v) _ hj,zero_mul,zero_mul])]
      simp only [stretch_on,sign,pad_on,at_signal]
      exact pays x ((D.valid hx best v x).mp h)

end Charts
end TriangleFree.Wiring.Panel

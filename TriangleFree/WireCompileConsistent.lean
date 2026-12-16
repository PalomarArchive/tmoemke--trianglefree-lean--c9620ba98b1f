-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompileUniform

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Charts
variable (D : P.Charts G M w)
variable [Nonempty P.I] {X : P.State} (hx : P.Valid X)
    (best : ∀ Y, P.Valid Y → P.score Y ≤ P.score X)

theorem part_index (v : P.I) :
    (D.uniform hx best).part (P.index v) = D.parts v :=
  congrArg D.parts (P.index.symm_apply_apply v)

omit [Nonempty P.I] in
theorem parts_on (v : P.I) (a b : Fin (P.cell v).width) (x : Transcript n m) :
    D.parts v (Fin.castLE (P.fits v) a) (Fin.castLE (P.fits v) b) x = D.part v a b x := by
  simp [parts,a.isLt,b.isLt]

theorem uniform_split (ok : D.Consistent) {z : Transcript n m} (hz : G.Admissible M z)
    (v : P.I) (a : Fin P.arity) (x : Transcript n m)
    (h : (D.uniform hx best).Sees ((D.uniform hx best).reader (P.index v,a)) x z) :
    (D.uniform hx best).signal ((D.uniform hx best).reader (P.index v,a)) x (P.index v,a) =
      ∑ b, (D.uniform hx best).part (P.index v) a b x := by
  rw [part_index]
  by_cases ha : a.val < (P.cell v).width
  · let i : Fin (P.cell v).width := ⟨a.val,ha⟩
    have e : (P.index v,a) = P.port ⟨v,i⟩ := rfl
    rw [e,D.reader_port] at h ⊢
    rw [D.signal_port,ok.split z hz v i x ((D.sees hx best _ x z).mp h)]
    rw [sum_trim (P.fits v) (fun b => D.parts v a b x) (fun b hb => by
      simp [parts,not_lt.mpr hb])]
    exact sum_congr rfl fun b _ => (D.parts_on v i b x).symm
  rw [D.signal_padding hx best _ _ (mt (P.port_iff v a).mp ha)]
  simp [parts,ha]

theorem uniform_cancel (ok : D.Consistent) {z : Transcript n m} (hz : G.Admissible M z)
    (v : P.I) (a b : Fin P.arity) (x y : Transcript n m)
    (h : (D.uniform hx best).Sees ((D.uniform hx best).reader (P.index v,a)) x z)
    (k : (D.uniform hx best).Sees ((D.uniform hx best).reader (P.index v,b)) y z) :
    (D.uniform hx best).part (P.index v) a b x = -(D.uniform hx best).part (P.index v) b a y := by
  rw [part_index]
  by_cases ha : a.val < (P.cell v).width
  · by_cases hb : b.val < (P.cell v).width
    · let i : Fin (P.cell v).width := ⟨a.val,ha⟩
      let j : Fin (P.cell v).width := ⟨b.val,hb⟩
      rw [show (P.index v,a) = P.port ⟨v,i⟩ from rfl,D.reader_port,D.sees] at h
      rw [show (P.index v,b) = P.port ⟨v,j⟩ from rfl,D.reader_port,D.sees] at k
      exact (D.parts_on v i j x).trans ((ok.cancel z hz v i j x y h k).trans
        (congrArg Neg.neg (D.parts_on v j i y).symm))
    simp [parts,hb]
  simp [parts,ha]

theorem uniform_consistent (ok : D.Consistent) : (D.uniform hx best).Consistent := by
  constructor
  · intro z hz p c seen x y h k
    by_cases active : ∃ q, P.port q = p
    · obtain ⟨q,rfl⟩ := active
      obtain ⟨v,rfl⟩ := P.index.surjective c
      rw [D.reader_port,D.sees] at h
      rw [D.sees] at k
      rw [D.reader_port,D.signal_port,D.signal_port]
      exact ok.agree z hz q v ((D.see_port hx best v q).mp seen) x y h k
    rw [D.signal_padding hx best _ _ active,D.signal_padding hx best _ _ active]
  · intro z hz p x y h k
    change (D.uniform hx best).Sees ((D.uniform hx best).reader (P.wires.rev p)) y z at k
    change (D.uniform hx best).signal ((D.uniform hx best).reader (P.wires.rev p)) y
      (P.wires.rev p) = _
    by_cases active : ∃ q, P.port q = p
    · obtain ⟨q,rfl⟩ := active
      rw [D.reader_port,D.sees] at h
      rw [P.rev_port,D.reader_port,D.sees] at k
      rw [P.rev_port,D.reader_port,D.reader_port,D.signal_port,D.signal_port]
      exact ok.paired z hz q x y h k
    rw [P.rev_padding active,D.signal_padding hx best _ _ active,
      D.signal_padding hx best _ _ active,neg_zero]
  · intro z hz v
    obtain ⟨i,rfl⟩ := P.index.surjective v
    exact D.uniform_split hx best ok hz i
  · intro z hz v
    obtain ⟨i,rfl⟩ := P.index.surjective v
    exact D.uniform_cancel hx best ok hz i
  · intro v x h
    obtain ⟨i,rfl⟩ := P.index.surjective v
    rw [D.valid] at h
    simp only [uniform,Equiv.symm_apply_apply]
    rw [Equiv.sum_comp P.index.symm (fun j => D.transfer i j x)]
    exact ok.pay i x h
  · intro z hz i j x y h k
    exact ok.reverse z hz _ _ x y h k

end Charts
end TriangleFree.Wiring.Panel

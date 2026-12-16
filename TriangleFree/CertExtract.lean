-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSplit

@[expose] public section

/-!
Isolate two consecutive insertions in a chosen block of the chronicle.
All displays before the first and after the second can be absorbed by
neighboring fragments. Only one intervening price and bit change is
needed. The resulting identity keeps the order of real visits at
each gate, including repeated visits in a single insertion.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P F : Cut W D K} {L : Fin n → List (ParitySite m)}
    {U B C V : List (Row n m)} {a b : Row n m}

theorem Chronicle.pair (h : P.Chronicle F L (U ++ (B ++ a :: b :: C) ++ V)) :
    ∃ (D' X Y Z E : Cut W D K) (J B' C' V' : Fin n → List (ParitySite m)) (i j : ℕ)
      (T : X.L.Round i) (S : Y.L.Round j) (r s : Port n m) (q : Port n m → ℝ)
      (A : Assignment n m) (c : Port n m → Bool) (act : Light Y.L Y.S Y.G q A c),
      P.Chronicle D' J U ∧ D'.Fragment X B' B ∧ X.Positive ∧ X.Step T Y r ∧
      (Y.refresh act).Positive ∧ (Y.refresh act).Step S Z s ∧ Z.Fragment E C' C ∧
      E.Fragment F V' V ∧ a = T.newRow X.B X.A X.c ∧ b = S.newRow Y.B A c ∧
      L = (fun v => J v ++ B' v ++ T.sites X.A v ++ S.sites A v ++ C' v ++ V' v) := by
  obtain ⟨E,_,V',head,post,rfl⟩ := h.split
  obtain ⟨D',J,_,start,block,rfl⟩ := head.split
  obtain ⟨I,B',_,before,rest,rfl⟩ := block.split
  obtain ⟨M,_,_,one,after,rfl⟩ := Fragment.split (R := [a]) (S := b :: C) rest
  obtain ⟨N,_,C',two,late,rfl⟩ := Fragment.split (R := [b]) (S := C) after
  obtain ⟨_,_,_,f,Y,i,T,r,_,_,_,_,px,first,rfl,rfl,ea⟩ := one.single
  obtain ⟨q,A,c,g,Z,j,S,s,_,_,_,last,py,second,rfl,rfl,eb⟩ := two.single
  have link : Z.Fragment (Z.refresh last) (fun _ => []) [] := .move .start last
  have right : Z.Fragment E C' C := by simpa using link.append late
  refine ⟨D',I.refresh f,Y,Z,E,J,B',C',V',i,j,T,S,r,s,q,A,c,g,
    start,.move before f,px,first,py,second,right,post,ea,eb,?_⟩
  funext v
  simp only [List.append_assoc]
  rfl

end TriangleFree.Search.Cut

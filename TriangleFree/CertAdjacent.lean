-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSplit

@[expose] public section

/-!
Expose adjacent rows with their two certified steps. Absorb any
intervening price changes into one refresh at the middle cut.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P Z : Cut W D K} {L : Fin n → List (ParitySite m)}
    {R S : List (Row n m)} {a b : Row n m}

theorem Chronicle.adjacent (hist : P.Chronicle Z L (R ++ a :: b :: S)) :
    ∃ (X Y Q : Cut W D K) (J M : Fin n → List (ParitySite m))
      (k j : ℕ) (T : X.L.Round k) (F : Y.L.Round j) (r s : Port n m)
      (q : Port n m → ℝ) (B : Assignment n m) (c : Port n m → Bool)
      (act : Light Y.L Y.S Y.G q B c),
      P.Chronicle X J R ∧ X.Positive ∧ (Y.refresh act).Positive ∧
      X.Step T Y r ∧ (Y.refresh act).Step F Q s ∧ Q.Fragment Z M S ∧
      L = (fun v => J v ++ T.sites X.A v ++ F.sites B v ++ M v) ∧
      a = T.newRow X.B X.A X.c ∧ b = F.newRow Y.B B c := by
  obtain ⟨U,J,D',pre,post,rfl⟩ := hist.split
  obtain ⟨V,I,N,one,rest,rfl⟩ := Fragment.split (R := [a]) (S := b :: S) post
  obtain ⟨V',K',M,two,tail,rfl⟩ := Fragment.split (R := [b]) (S := S) rest
  obtain ⟨_,_,_,init,Y,k,T,r,_,_,_,mid,pos,first,rfl,rfl,ha⟩ := one.single
  obtain ⟨q,B,c,act,Q,j,F,s,_,_,_,out,live,next,rfl,rfl,hb⟩ := two.single
  exact ⟨U.refresh init,Y,Q,J,M,k,j,T,F,r,s,q,B,c,act,pre.move init,pos,live,first,next,
    by simpa using (Fragment.move (P := Q) .start out).append tail,by simp only [List.append_assoc]; rfl,ha,hb⟩

end TriangleFree.Search.Cut

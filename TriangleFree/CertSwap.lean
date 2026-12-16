-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapMake

@[expose] public section

/-!
Interchange two adjacent independent certified insertions. The new
certificates need only equal-score pairs at the appropriate cuts.
Both input cuts are positive and the terminal cut is unchanged,
so an existing continuation applies verbatim.
-/
namespace TriangleFree.Search.Cut.Chronicle
open TriangleFree.Dual Layout.Round

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y Z : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j}
    {r s : Port n m} {u : Port n m → ℝ} {B U : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u B c} {L : Fin n → List (ParitySite m)}
    {H : List (Row n m)}

theorem swap_zero (hist : P.Chronicle X L H)
    (first : X.Step T Y r) (next : (Y.refresh act).Step S Z s)
    (pos : X.Positive) (live : (Y.refresh act).Positive)
    (stay : T.fresh ∈ S.untouched) (apart : ∀ a, ¬S.away a → T.away a)
    (base : accepts X.S U)
    (pairS : S.ZeroPair B X.S (shift X.G (u-Z.p)))
    (pairT : T.ZeroPair X.A (S.dom B X.S)
      (shift (S.score B X.S (shift X.G (u-Z.p))) (X.p-Y.p))) :
    P.Chronicle Z (fun v => L v ++ S.sites B v ++ T.sites X.A v)
      (H ++ [S.newRow Y.B B c] ++ [T.newRow X.B X.A X.c]) := by
  obtain ⟨R,Q,back,fwd,keep,layout⟩ :=
    T.swap_with S first.pos next.pos first.layout stay apart
  have sep := T.clear_either S first.pos first.layout stay apart
  obtain ⟨a,b,d,e,af,ap,rb,ds,df,dp,qe,dt⟩ :=
    swap_prices first.prices next.prices first.layout pos live sep back fwd
  let in1 : Light X.L X.S X.G a B c := ⟨af⟩
  have initial := hist.move in1
  have ps : R.ZeroPair B X.S (shift X.G (a-b)) := by
    rw [ds]
    exact back.zero_pair pairS
  obtain ⟨store,one⟩ := initial.make_pair next.pos (back.gate next.allowed.gate)
    (back.last next.allowed.last) (back.across next.allowed.across) base ps rb s
    (back.fresh ▸ next.root)
  let I : Cut W D K := ⟨_,_,_,_,store,b,R.project B B,c,⟨rb.next⟩⟩
  have st : (X.refresh in1).Step R I s := one
  let in2 : Light I.L I.S I.G d X.A X.c := ⟨df⟩
  have again := (initial.push ap st).move in2
  have pt : Q.ZeroPair X.A I.S (shift I.G (d-e)) := by
    change Q.ZeroPair X.A (R.dom B X.S) (shift (R.score B X.S (shift X.G (a-b))) (d-e))
    rw [dt,ds,← back.dom,← back.score]
    exact fwd.zero_pair pairT
  have witness : accepts I.S (R.project B U) := fun v => Finset.mem_image_of_mem _ (base v)
  have al : (I.refresh in2).Allowed Q e := ⟨fwd.gate first.allowed.gate,
    fwd.last first.allowed.last,fwd.across first.allowed.across,
    Q.certified_of_zeroPair (fwd.gate first.allowed.gate) (c := X.c)
      (fwd.across first.allowed.across) witness pt⟩
  obtain ⟨O,last,done⟩ := (I.refresh in2).contract Q first.pos al qe
    (again.projection.gates.test again.projection.bare Q) r (fwd.fresh ▸ first.root)
  have eq := first.swap_eq next st last sep back fwd stay keep layout ds
    (by rw [done]; exact dt)
  have final := (again.push dp last).replace eq (by simp)
  have rowR : R.newRow X.B B c = S.newRow Y.B B c := by
    rw [first.two_new (B := B) (c := c) sep]
    unfold newRow
    rw [back.renew,back.fresh]
  have rowQ : Q.newRow I.B X.A X.c = T.newRow X.B X.A X.c := by
    have rev (p) : R.Clear p ∨ Q.Clear p :=
      (sep p).symm.imp (back.clear p).mp (fwd.clear p).mp
    refine (st.two_new (B := X.A) (c := X.c) rev).trans ?_
    change Q.fresh.image (Q.renew X.B.frame.lab (directions X.A X.c)) = _
    rw [← fwd.fresh,← fwd.renew]
    rfl
  change P.Chronicle Z (fun v => L v ++ R.sites B v ++ Q.sites X.A v)
    (H ++ [R.newRow X.B B c] ++ [Q.newRow I.B X.A X.c]) at final
  simp only [rowR,rowQ,← back.sites,← fwd.sites] at final
  exact final

end TriangleFree.Search.Cut.Chronicle

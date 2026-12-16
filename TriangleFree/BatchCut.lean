-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchHistory

@[expose] public section

/-!
Select a cut whose retained rows all have positive fees and whose
remaining rows all have zero fees. Keep the actual evidence for
continuing paths from the retained cut, including across resets.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {s t : Fin n → GateTrack m}
    {π ρ : Fin n → Finset (GateKey m)}

theorem Inverted.mono (inv : P.Inverted π Z V) (incl : ∀ v, π v ⊆ ρ v) :
    P.Inverted ρ Z V := by
  obtain ⟨A,b,c,h,j⟩ := inv
  exact ⟨A,b.mono incl,c.mono incl,h,j⟩

theorem Ledger.cut (hist : P.Ledger X t) (nn : ∀ a ∈ X.H, 0 ≤ V.payment.fee a) :
    (∃ Y u, P.Ledger Y u ∧ Y.GateStack (fun v => (t v).keys) X ∧ Y.Continues X ∧
      (∀ a ∈ Y.H, 0 < V.payment.fee a) ∧ (∀ a ∈ X.H, a ∉ Y.H → V.payment.fee a = 0)) ∨
    P.Inverted (fun v => (t v).keys) X V := by
  induction hist with
  | start bare =>
    exact .inl ⟨P,_,.start bare,.start,.refl _,by simp [bare.empty],fun _ ha no => (no ha).elim⟩
  | @next A B u w past part cont track incl size ih =>
    by_cases zero : ∀ a ∈ B.H, a ∉ A.H → V.payment.fee a = 0
    · rcases ih (fun _ ha => nn _ (part.subset ha)) with
        ⟨Y,f,early,post,ref,live,dead⟩ | inv
      · refine .inl ⟨Y,f,early,(post.mono incl).append part,ref.trans cont,live,fun a ha no => ?_⟩
        by_cases h : a ∈ A.H
        · exact dead a h no
        exact zero _ ha h
      exact .inr ((inv.mono incl).append part)
    push Not at zero
    obtain ⟨a,ha,out,ne⟩ := zero
    have pos := lt_of_le_of_ne (nn _ ha) (Ne.symm ne)
    by_cases old : ∃ b ∈ A.H, V.payment.fee b = 0
    · exact .inr ⟨A,past.gates.mono incl,part,old,a,ha,out,pos⟩
    refine .inl ⟨B,_,.next past part cont track incl size,.start,.refl _,fun b hb => ?_,
      fun _ hh no => (no hh).elim⟩
    by_cases mem : b ∈ A.H
    · exact lt_of_le_of_ne (nn _ hb) (fun e => old ⟨b,mem,e.symm⟩)
    have eq : b = a := by
      rcases size with same | ⟨h,add⟩
      · exact (mem (same ▸ hb)).elim
      rw [add] at ha hb
      exact ((Finset.mem_insert.mp hb).resolve_right mem).trans
        ((Finset.mem_insert.mp ha).resolve_right out).symm
    rw [eq]
    exact pos

end TriangleFree.Search.Position

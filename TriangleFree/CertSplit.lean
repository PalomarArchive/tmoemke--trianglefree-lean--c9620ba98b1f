-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertChronicle
public import TriangleFree.CertFragment

@[expose] public section

/-!
Cut a chronicle at any row boundary. The suffix records its own
visits, so it can also be used with a different certified prefix.
A fragment containing one row consists of one push and two changes
of the displayed prices and bits, either of which may be trivial.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open Position (forestAt)

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y Z : Cut W D K} {L J : Fin n → List (ParitySite m)}
    {R S : List (Row n m)} {a : Row n m}

theorem Chronicle.fragment (h : P.Chronicle X L R) : P.Fragment X L R := by
  induction h with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ pos step ih => exact .push ih pos step

theorem Chronicle.append (h : P.Chronicle X L R) (t : X.Fragment Y J S) :
    P.Chronicle Y (fun v => L v ++ J v) (R ++ S) := by
  induction t with
  | start => simpa
  | move _ act ih => exact .move ih act
  | push _ pos step ih => simpa only [List.append_assoc] using Chronicle.push ih pos step

theorem Chronicle.append_gates (h : P.Chronicle X L R) (t : X.Fragment Y J S) :
    X.GateStack (fun v => (forestAt (fun v => L v ++ J v) v).keys) Y := by
  induction t with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | @push B C F G i T r prev pos step ih =>
    simp only [← List.append_assoc]
    rw [(h.append prev).projection.append (T.sites B.A)]
    exact .push (ih.mono (fun v _ hx => (step.keys_add _ _ _).mpr (.inl hx))) step
      (fun v s hs => (step.keys_add _ _ _).mpr (.inr ⟨s,hs,rfl⟩))

theorem Fragment.split (h : P.Fragment X L (R ++ S)) :
    ∃ Y J F, P.Fragment Y J R ∧ Y.Fragment X F S ∧ L = (fun v => J v ++ F v) := by
  generalize eq : R ++ S = U at h
  induction h generalizing S with
  | start =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨P,_,_,.start,.start,rfl⟩
  | move _ act ih =>
    obtain ⟨B,J,F,pre,post,e⟩ := ih eq
    exact ⟨B,J,F,pre,.move post act,e⟩
  | @push B C F G i T r prev pos step ih =>
    rcases List.eq_nil_or_concat S with rfl | ⟨A,b,rfl⟩
    · rw [List.append_nil] at eq
      subst R
      exact ⟨C,_,_,.push prev pos step,.start,by simp⟩
    rw [List.concat_eq_append,← List.append_assoc] at eq
    have e := List.append_inj_left' eq rfl
    have last := List.cons.inj (List.append_inj_right' eq rfl) |>.1
    obtain ⟨Y,J,H,pre,post,t⟩ := ih e
    subst b
    rw [List.concat_eq_append]
    exact ⟨Y,J,_,pre,.push post pos step,by rw [t]; simp [List.append_assoc]⟩

theorem Chronicle.split (h : P.Chronicle X L (R ++ S)) :
    ∃ Y J F, P.Chronicle Y J R ∧ Y.Fragment X F S ∧ L = (fun v => J v ++ F v) := by
  obtain ⟨Y,J,F,pre,post,e⟩ := h.fragment.split
  exact ⟨Y,J,F,by simpa using (Chronicle.start h.projection.bare).append pre,post,e⟩

theorem Fragment.empty (h : P.Fragment X L []) :
    ∃ q A c, ∃ act : Light P.L P.S P.G q A c, X = P.refresh act ∧ L = fun _ => [] := by
  generalize eq : ([] : List (Row n m)) = U at h
  induction h with
  | start => exact ⟨_,_,_,P.now,rfl,rfl⟩
  | @move X L R q A c _ act ih =>
    obtain ⟨_,_,_,_,rfl,rfl⟩ := ih eq
    exact ⟨q,A,c,act,rfl,rfl⟩
  | push => simp at eq

theorem Fragment.single (h : P.Fragment X L [a]) :
    ∃ (q : Port n m → ℝ) (A : Assignment n m) (c : Port n m → Bool)
      (act : Light P.L P.S P.G q A c) (Y : Cut W D K) (i : ℕ)
      (T : P.L.Round i) (r : Port n m) (q' : Port n m → ℝ)
      (A' : Assignment n m) (c' : Port n m → Bool) (last : Light Y.L Y.S Y.G q' A' c'),
      (P.refresh act).Positive ∧ (P.refresh act).Step T Y r ∧ X = Y.refresh last ∧
      L = T.sites A ∧ a = T.newRow P.B A c := by
  generalize eq : [a] = U at h
  induction h with
  | start => contradiction
  | @move X L R q A c _ act ih =>
    obtain ⟨p,B,d,f,Y,i,T,r,_,_,_,_,pos,step,rfl,e,j⟩ := ih eq
    exact ⟨p,B,d,f,Y,i,T,r,q,A,c,act,pos,step,rfl,e,j⟩
  | @push B C F G i T r prev pos step =>
    have e : [] ++ [a] = G ++ [T.newRow B.B B.A B.c] := eq
    have empty := List.append_inj_left' e rfl
    have last := List.cons.inj (List.append_inj_right' e rfl) |>.1
    subst G
    obtain ⟨q,A,c,act,rfl,rfl⟩ := prev.empty
    exact ⟨q,A,c,act,C,i,T,r,_,_,_,C.now,pos,step,rfl,by funext v; exact List.nil_append _,last⟩

end TriangleFree.Search.Cut

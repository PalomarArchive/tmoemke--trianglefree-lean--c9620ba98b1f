-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertContact
public import TriangleFree.CertBlocks
public import TriangleFree.CertTied

@[expose] public section

/-!
The references at a positive contact certify every order in the
tied block. The price after its last step is obtained by pulling the
terminal prices through the entire lower suffix. The two exchanged
steps preserve the terminal representation and the local forest.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}

theorem resolve_ties (P : Position W D K) :
    ∀ (F : Position W D K) f R, F.PriceEndpoint f →
      HeightOrder.PositiveBlocks F.rowHeight (P.ByOrder F f) R := by
  apply ByOrder.blocks
  intro F f L U B C V a b H point hist forest pos _ flat low
  obtain ⟨O,X,Y,Z,E,J,B',C',V',i,j,T,S,r,s,u,A,c,act,h,early,px,first,
    py,next,late,post,rfl,rfl,rfl⟩ := hist.pair
  subst f
  obtain ⟨w,tail⟩ := post.pull F.p
  obtain ⟨q,right⟩ := late.pull w
  obtain ⟨p,left⟩ := early.pull (X.before T Y ((Y.refresh act).before S Z q))
  have block := (Cut.Pull.push (.move (.push left px first) act) py next).append right
  have refs : ∀ v, (forestAt (fun v =>
      J v ++ (B' v ++ T.sites X.A v ++ S.sites A v ++ C' v) ++ V' v) v).Refs
      (D v) (F.paid v) := by
    simpa only [List.append_assoc] using point.refs
  have uniform : ∀ t ∈ B ++ [T.newRow X.B X.A X.c] ++ [S.newRow Y.B A c] ++ C,
      F.rowHeight t = H := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using flat
  have corrections := Cut.Pull.tied h block tail pos uniform low refs
  have result := h.contact left px first py next (late.append post)
    (fun t ht => flat t (List.mem_append_left _ ht))
    (flat _ (List.mem_append_right _ List.mem_cons_self))
    (flat _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) corrections
  simpa only [List.append_assoc,List.cons_append] using result

end TriangleFree.Search.Position

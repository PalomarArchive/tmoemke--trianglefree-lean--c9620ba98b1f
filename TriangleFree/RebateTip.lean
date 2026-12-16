-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustRoot
public import TriangleFree.AdjustAttach

@[expose] public section

/-! All tips outside a doubly marked edge are children, and a tree with
at least one extra vertex always has such a tip. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k p : Fin n} {U V : Finset (Fin n)} {e : Fin m}
    {W B L : ℚ}

/-- A mark entering a route to the center from outside its support
must itself come from the opposite central endpoint. -/
theorem Route.enter_center (r : P.Route p a V W B L) (l : P.Laws)
    (ab : P.Mark a b) (ba : P.Mark b a) (kp : P.Mark k p) (out : k ∉ V) :
    k = b := by
  induction r generalizing k with
  | point => exact l.unique kp ba
  | @step p j a V W B L e h g hn tail ih =>
    have kj : k ≠ j := fun eq => out (mem_insert_of_mem (eq.symm ▸ tail.first))
    have pair := kp.child l ⟨e,h,g⟩ kj
    have pb := ih ab ba pair.1 hn
    subst p
    exact (out (mem_insert_of_mem ((l.unique kp ab).symm ▸ tail.last))).elim

theorem Tip.outward (t : P.Tip U k p e) (l : P.Laws) (tree : P.Tree U)
    (ab : P.Mark a b) (ba : P.Mark b a) (ha : a ∈ U) (hb : b ∈ U)
    (ka : k ≠ a) (kb : k ≠ b) : P.Parent k p := by
  have no : ¬ P.Mark k p := by
    intro mark
    have pr := tree.prune t
    have hp := mem_erase.mpr ⟨t.link.ne.symm,t.parent⟩
    have hb' : b ∈ U.erase k := mem_erase.mpr ⟨kb.symm,hb⟩
    obtain ⟨_,sub,_,_,_,r⟩ := pr p hp a (mem_erase.mpr ⟨ka.symm,ha⟩)
    have eq := r.enter_center l ab ba mark (fun hk => (mem_erase.mp (sub hk)).1 rfl)
    exact notMem_erase _ _ (eq.symm ▸ hb')
  exact ⟨(l.marked t.adj).resolve_left no,no⟩

theorem Tree.off_center (tree : P.Tree U) (l : P.Laws) (ab : P.Adj a b)
    (ha : a ∈ U) (hb : b ∈ U) (big : 2 < U.card) :
    ∃ k p e, P.Tip U k p e ∧ k ≠ a ∧ k ≠ b := by
  obtain ⟨k,p,e,t⟩ := tree.tip l (by omega)
  obtain ⟨j,q,f,jk,s⟩ := tree.other l t
  have pj := t.parent_ne tree s jk.symm big
  by_cases ka : k = a
  · subst k
    exact ⟨j,q,f,s,jk,fun jb => pj ((t.only b hb ab).symm.trans jb.symm)⟩
  by_cases kb : k = b
  · subst k
    exact ⟨j,q,f,s,fun ja => pj ((t.only a ha ab.symm).symm.trans ja.symm),jk⟩
  exact ⟨k,p,e,t,ka,kb⟩

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j p : Fin n} {U : Finset (Fin n)} {x : Word m × β} {e : Fin m}


theorem Tip.reserve (a : P.Tip U i p e) (j : Fin n) :
    holes U i j = holes (U.erase i) p j + (slot i + slot p) := by
  have eq : del U = del (U.erase i) + (slot i + slot i) := by
    simpa only [insert_erase a.mem] using del_insert_slot (notMem_erase i U)
  funext v
  simp only [holes,eq,Pi.sub_apply,Pi.add_apply]
  ring

theorem Tip.parent_free (a : P.Tip U i p e) (hx : P.Valid (holes U i j) x)
    (h : p ≠ j) : G.degree x.1 p ≤ 0 := by
  apply P.deleted hx
  simp [holes,del,slot,a.parent,a.link.ne.symm,h]

theorem Tip.insert_valid (a : P.Tip U i p e) (hx : P.Valid (holes U i j) x) (h : p ≠ j) :
    P.Valid (holes (U.erase i) p j) (put x.1 e true, x.2) ∧
    P.pay (put x.1 e true, x.2) = P.pay x + P.w e := by
  have hp := a.parent_free hx h
  rw [a.reserve j] at hx
  exact P.place a.link hx (a.link.symm.absent hp) (hx.1.put_free a.link.symm hp)

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookPair
public import TriangleFree.HubAccount

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}
variable {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    {f h u : ι → Fin n} {tag : ι → Option (Fin m)} {g : ι → ℚ} {s t : ι}
    {pages : Fin m → Finset G.Page} {q r : ι × ι}

/-- Upper inequality for an arbitrary number of book arguments. The
pairing, all routes, the restored solutions and the injection of
corrections into completed pages are constructed in the proof. -/
theorem BookSlots.upper (D : P.BookSlots T own a b A f h u tag g pages)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid (demand T f A) x) (miss : Blank (P.removed T) x.1)
    (p : Fin m → Bool)
    (cong : ∀ v, Even ((∑ i ∈ A, if h i = v then 1 else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (p e).toNat)) :
    P.pay x + (∑ i ∈ A, g i) + (∑ v ∈ T, P.assigned T own v) -
      (∑ i ∈ A, P.assigned T own (h i) / 2) +
      (∑ e ∈ P.treeEdges T, bit (p e) * (P.budget a b e / 2 -
        ∑ K ∈ pages e, P.pagePrice a b K)) ≤ P.opt 0 := by
  obtain ⟨C,z,pairs,valid,le⟩ :=
    argument_pairs ev D.fits (even_arguments A h p cong) hx (P.removed_meets T) miss
  have two := fun q (hq : q ∈ C) =>
    D.pair R l ev (pairs.ends hq).1 (pairs.ends hq).2.1 (pairs.ne hq)
      (valid q hq).1 (valid q hq).2
  choose! path hit prop using two
  have acc := R.account l ev pairs h p path (fun q hq => (prop q hq).1) cong pages D.listed hit
    (by
      intro q hq e K eq
      obtain ⟨he,hp,hk,_⟩ := (prop q hq).2.1 e K eq
      exact ⟨he,hp,hk⟩)
    (by
      intro q hq r hr e K eq er
      obtain ⟨he,_,hk,lab⟩ := (prop q hq).2.1 e K eq
      exact D.once pairs hq hr (D.listed e he K hk).2 lab ((prop r hr).2.1 e K er).2.2.2)
  have bound := sum_le_sum (s := C) (fun q hq => (prop q hq).2.2)
  rw [sum_add_distrib,pairs.total g,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    pairs.total (fun i => P.assigned T own (h i) / 2)] at bound
  rw [sum_sub_distrib] at le
  linarith only [bound,le,acc,R.total l ev]

end TriangleFree.Forest.Model

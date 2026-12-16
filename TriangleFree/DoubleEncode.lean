-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleStar

@[expose] public section

/-! Every feasible choice in the doubled graph induces a legal transcript
for the elementary star checks. Any further checks are independent of
this encoding lemma. -/
namespace TriangleFree.Graph
open DoubleWord
variable {n m : ℕ} (G : Graph n m) {B : DoubleWord n m}
    (hB : G.DoubleFeasible B) (tags : Fin n → Fin 8 → Fin 3)

theorem encode_pick (test : Finset (Fin n × Star m) → Prop) (i : Fin m) :
    (G.starSpec test).pick i (G.encodeStar hB tags ((G.starSpec test).read i)) = first B i := by
  apply Bool.eq_iff_iff.mpr
  simp [starSpec, encodeStar, starPart]

variable {s : Finset (Fin n × Star m)}

theorem encode_side (hs : ∀ v a, (v,a) ∈ s → G.encodeStar hB tags v = a)
    (side : Star m → Small m) (X : Word m) (hx : G.Feasible X)
    (eq : ∀ v, (side (G.encodeStar hB tags v)).val = G.starEdges X v)
    (tight : ∀ v, G.degree X v + slack B v = 2) :
    G.StarSide s side := by
  have mem (v a) (ha : (v,a) ∈ s) (i : Fin m) :
      i ∈ (side a).val ↔ ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ X i = true := by
    rw [← hs v a ha, eq, mem_starEdges]
  constructor
  · intro v a ha i hi
    exact ((mem v a ha i).mp hi).1
  · intro v a ha
    rw [← hs v a ha, eq, card_starEdges]
    exact tight v
  · intro i a b ha hb
    simp [mem _ a ha i, mem _ b hb i]
  · intro i j k ht u a v b w c ha hb hc hi hj hk
    have fst := ((mem _ _ ha i).mp hi).2
    have snd := ((mem _ _ hb j).mp hj).2
    have thd := ((mem _ _ hc k).mp hk).2
    exact Bool.false_ne_true ((hx.2 i j k ht fst snd).symm.trans thd)

theorem encode_ok (hs : ∀ v a, (v,a) ∈ s → G.encodeStar hB tags v = a) : G.starOK s :=
  ⟨G.encode_side hB tags hs _ _ hB.left (fun _ => rfl) hB.tightLeft,
   G.encode_side hB tags hs _ _ hB.right (fun _ => rfl) hB.tightRight⟩

end TriangleFree.Graph

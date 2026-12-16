-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardBalance
public import TriangleFree.ForwardSplit
public import TriangleFree.ForwardHub

@[expose] public section

/-! A book repair preserves the multiplicity at every tip, since it
keeps both the union and the intersection of its two spoke sets.
Summing gives the original occupancy even at a tip shared by books. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K : G.Page} {X : Word m}

noncomputable def tipId (e : Fin m) (K : G.Page) : Fin n :=
  let z := G.edge (spokeId e (G.edge e).1 K)
  if z.1 = (G.edge e).1 then z.2 else z.1

theorem Frame.tip_id (H : Frame K w u v e f g) : tipId e K = w := by
  rcases H.E with he | he
  · rcases H.H with h|h <;> simp [tipId,he,H.spoke_id,h,H.H.ne]
  · rcases H.F with h|h <;> simp [tipId,he,H.flip.spoke_id,h,H.F.ne]

noncomputable def tips (e : Fin m) (i : Fin n) (U V : Finset G.Page) : ℕ :=
  (U.filter (fun K => tipId e K = i)).card + (V.filter (fun K => tipId e K = i)).card

theorem ValidBook.tips_eq {h p : Bool} {C : ℕ} {U V U' V' : Finset G.Page}
    (B : ValidBook h C U V p U' V') (e : Fin m) (i : Fin n) :
    tips e i U' V' = tips e i U V := by
  have total (A D : Finset G.Page) : tips e i A D = tips e i (A ∪ D) (A ∩ D) := by
    rw [tips,tips,filter_union,filter_inter_distrib,card_union_add_card_inter]
  rw [total U' V',B.union,B.inter,← total U V]

omit [Fintype β] in
theorem fan_tips (P : Model G β) (X : Word m) (e : Fin m) (hu : u ∈ T) (out : i ∉ T) :
    (∑ K ∈ P.fan T X e u, countAt G i (spokeId e u K)) =
      ((P.fan T X e u).filter fun K => tipId e K = i).card := by
  rw [card_filter]
  refine sum_congr rfl fun K hk => ?_
  obtain ⟨_,_,_,_,_,_,H,_⟩ := mem_fan.mp hk
  have ne : u ≠ i := fun eq => out (eq ▸ hu)
  simp only [H.spoke_id,H.tip_id,countAt_link H.H,ne,↓reduceIte,add_zero]

theorem HubPlan.tip_eq (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) (i : Fin n) (p : Fin m → Bool) (U V : Fin m → Finset G.Page)
    (valid : ∀ e ∈ P.treeEdges T, ValidBook (X e) (P.routed T X e).card
      (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2) (p e) (U e) (V e))
    (out : i ∉ T) :
    P.occupied T X i = ∑ e ∈ P.treeEdges T, tips e i (U e) (V e) := by
  have off (e : Fin m) (both : (G.edge e).1 ∈ T ∧ (G.edge e).2 ∈ T) :
      countAt G i e = 0 := by
    have left : (G.edge e).1 ≠ i := fun eq => out (eq ▸ both.1)
    have right : (G.edge e).2 ≠ i := fun eq => out (eq ▸ both.2)
    simp [countAt,left,right]
  have edges : (∑ e ∈ (P.treeEdges T).filter (fun e => X e = true), countAt G i e) = 0 :=
    sum_eq_zero fun e he => off e (mem_treeEdges.mp (mem_filter.mp he).1).2
  have chords : (∑ K ∈ P.chords T X, countAt G i (P.chordOf T K)) = 0 :=
    sum_eq_zero fun _ hk => off _ (P.chordOf_spec l hk).1.hubs
  rw [occupied,R.removed_sum l ev X (countAt G i),edges,chords,zero_add,zero_add]
  apply sum_congr rfl
  intro e he
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  rw [(valid e he).tips_eq e i,P.fan_tips X e hu out,P.fan_tips X e hv out]
  rfl

end TriangleFree.Forest.Model

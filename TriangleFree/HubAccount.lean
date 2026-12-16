-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubHits
public import TriangleFree.HubCharges

@[expose] public section

/-! The sum of book bonuses and page charges fits the total half length
of the routes. Vertex parity determines the bit on every tree edge,
and each charged page uses a distinct route on that edge. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {d : Fin m} {own : Fin m → Fin n}

theorem HubPlan.account (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    (pairs : Pairing A C) (h : ι → Fin n) (p : Fin m → Bool)
    (path : ι × ι → Finset (Fin m))
    (routes : ∀ q ∈ C, ∃ V ⊆ T, ∃ W B L, P.Route (h q.1) (h q.2) V W B L ∧ path q = P.treeEdges V)
    (cong : ∀ v, Even ((∑ i ∈ A, if h i = v then 1 else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (p e).toNat))
    (pages : Fin m → Finset G.Page)
    (listed : ∀ e ∈ P.treeEdges T, ∀ K ∈ pages e, K ∈ P.T ∧ e ∈ K.val)
    (hit : ι × ι → Option (Fin m × G.Page))
    (ok : ∀ q ∈ C, ∀ e K, hit q = some (e,K) → e ∈ P.treeEdges T ∧ e ∈ path q ∧ K ∈ pages e)
    (inj : ∀ q ∈ C, ∀ r ∈ C, ∀ e K, hit q = some (e,K) → hit r = some (e,K) → q = r) :
    (∑ e ∈ P.treeEdges T, bit (p e) * (P.budget a b e / 2 - ∑ K ∈ pages e, P.pagePrice a b K)) +
      (∑ q ∈ C, hitPrice (P.pagePrice a b) (hit q)) ≤
        ∑ q ∈ C, ∑ e ∈ path q, P.budget a b e / 2 := by
  obtain ⟨U,cap,eq⟩ := hit_sum C path (P.treeEdges T) pages (P.pagePrice a b) hit ok inj
  have parity := flow_parity l pairs h p path routes cong
  have sub (q) (hq : q ∈ C) : path q ⊆ P.treeEdges T := by
    obtain ⟨_,sv,_,_,_,_,path_eq⟩ := routes q hq
    rw [path_eq]
    intro e he
    obtain ⟨ge,i,j⟩ := mem_treeEdges.mp he
    exact mem_treeEdges.mpr ⟨ge,sv i,sv j⟩
  rw [eq,← traffic_sum C path _ sub (fun e => P.budget a b e / 2),← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have le := R.bracket l ev he (p e) (traffic C path e) (parity e he) (U e) (pages e)
    (cap e he).1 (listed e he) (cap e he).2
  linarith only [le]

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarScreen
public import TriangleFree.StarSparse
public import TriangleFree.StarVisible

@[expose] public section

/-! Adaptive exploration from a reported triangle. The component may grow
as answers arrive. Previously reached sites persist, so each new question
increases the number of queried sites inside the current component. -/
namespace TriangleFree.Graph
open Visible Query Finset
open scoped Classical

variable {n m k : ℕ} (G : Graph n m) {M : Word m} {test : StarTest n m}
    {P : Law (Fin n) (Star m) k} {s : Finset (Fin n × Star m)} {A : Finset (Fin n)}

theorem component_grows {u v : Finset (Fin n × Star m)} (h : u ⊆ v)
    (a : Tri (G.unionAdj M (reported u)) A) :
    Tri (G.unionAdj M (reported v)) A ∧
    component (G.unionAdj M (reported u)) A ⊆ component (G.unionAdj M (reported v)) A := by
  have up (x y) (e : G.unionAdj M (reported u) x y) : G.unionAdj M (reported v) x y := by
    refine e.imp_right fun p => ?_
    simp only [paint,decide_eq_true_eq] at p ⊢
    obtain ⟨i,hi,he⟩ := p
    obtain ⟨z,b,hz,g⟩ := (reported_iff i).mp hi
    exact ⟨i,(reported_iff i).mpr ⟨z,b,h hz,g⟩,he⟩
  have keep (B) (t : Tri (G.unionAdj M (reported u)) B) :
      Tri (G.unionAdj M (reported v)) B :=
    ⟨t.1,fun x hx y hy d => up _ _ (t.sub hx hy d)⟩
  refine ⟨keep _ a,fun x hx => ?_⟩
  obtain ⟨B,⟨j,T,r⟩,b⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,B,⟨j,T,r.src,r.dst,
    fun i hi => keep _ (r.all i hi),r.next⟩,b⟩

variable (hm : G.Feasible M) (sound : Sound (G.starSpec test) P)
    (short : ∀ t, test t → G.Short M (reported t)) (pos : 0 < P.mass s)
    (budget : s.card + 13 < k) (tri : Tri (G.unionAdj M (reported s)) A)
include hm sound short pos budget tri

theorem explore_induction (Goal : StarTest n m)
    (leaves : ∀ t, s ⊆ t → t.card ≤ s.card + 13 → 0 < P.mass t →
      Tri (G.unionAdj M (reported t)) A →
      (∀ v ∈ component (G.unionAdj M (reported t)) A, innerQuery t v) → Goal t)
    (step : ∀ t, s ⊆ t → t.card < s.card + 13 → 0 < P.mass t →
      Tri (G.unionAdj M (reported t)) A →
      ∀ v ∈ component (G.unionAdj M (reported t)) A, ¬ innerQuery t v →
      (∀ a, 0 < P.mass (insert (v,a) t) → Goal (insert (v,a) t)) → Goal t) :
    Goal s := by
  let C (t : Finset (Fin n × Star m)) := component (G.unionAdj M (reported t)) A
  let H (t : Finset (Fin n × Star m)) := (C t).filter (innerQuery t)
  have aux (d : ℕ) (t : Finset (Fin n × Star m)) (st : s ⊆ t)
      (mass : 0 < P.mass t) (a : Tri (G.unionAdj M (reported t)) A)
      (time : t.card ≤ s.card + 13) (used : t.card ≤ s.card + (H t).card)
      (fuel : 13 ≤ d + (H t).card) : Goal t := by
    induction d using Nat.strong_induction_on generalizing t with
    | ind d ih =>
      by_cases done : ∀ v ∈ C t, innerQuery t v
      · exact leaves t st time mass a done
      push Not at done
      obtain ⟨v,hv,nv⟩ := done
      have tk := time.trans_lt budget
      have bound : (C t).card ≤ 13 :=
        (short t (sound t tk.le mass).2).bound hm (G.report_ok sound tk mass) a
      have strict : (H t).card < (C t).card := card_lt_card
        ⟨filter_subset _ _,fun h => nv (mem_filter.mp (h hv)).2⟩
      refine step t st (by omega) mass a v hv nv ?_
      intro b p
      let u := insert (v,b) t
      have grow : t ⊆ u := subset_insert _ _
      obtain ⟨au,cu⟩ := G.component_grows grow a
      have newer : (H t).card < (H u).card := by
        apply card_lt_card
        constructor
        · intro z hz
          obtain ⟨c,w,hw⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨cu c,w,grow hw⟩
        · intro sub
          have query : v ∈ H u := mem_filter.mpr ⟨cu hv,b,mem_insert_self ..⟩
          exact nv (mem_filter.mp (sub query)).2
      have add : u.card ≤ t.card + 1 := card_insert_le _ _
      exact ih (d-1) (by omega) u (st.trans grow) p au (by omega) (by omega) (by omega)
  exact aux 13 s (Subset.refl _) pos tri (by omega) (by omega) (by omega)

theorem explore_positive :
    ∃ t, s ⊆ t ∧ t.card ≤ s.card + 13 ∧ 0 < P.mass t ∧
      Tri (G.unionAdj M (reported t)) A ∧
      ∀ v ∈ component (G.unionAdj M (reported t)) A, innerQuery t v := by
  refine G.explore_induction hm sound short pos budget tri (fun _ =>
    ∃ t, s ⊆ t ∧ t.card ≤ s.card + 13 ∧ 0 < P.mass t ∧
      Tri (G.unionAdj M (reported t)) A ∧
      ∀ v ∈ component (G.unionAdj M (reported t)) A, innerQuery t v)
    (fun t sub time p a done => ⟨t,sub,time,p,a,done⟩) ?_
  intro t _ time mass _ v _ _ all
  obtain ⟨b,p⟩ := P.positive_answer (time.trans budget) mass v
  exact all b p

end TriangleFree.Graph

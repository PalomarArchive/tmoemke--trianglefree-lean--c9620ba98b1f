-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightBlue

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

theorem Needs.old (l : P.Laws) (need : P.Needs T M N pay e K)
    (off : M e = false) : K ∈ P.routed T M e := by
  obtain ⟨w,u,v,f,H,hf⟩ := need.frame l
  obtain ⟨_,_,sel⟩ := need.2.2.2.resolve_left (by simp [off])
  exact mem_routed.mpr ⟨mem_chords.mpr ⟨need.1.page,w,u,v,_,e,f,H,need.2.1,hf,sel⟩,
    H.swap.mem⟩

/-- For every live tree edge the ordinary book turns and local
capacity tests suffice to pay every assigned charge. This includes
invisible spokes in the union and invisible chords in the hybrids.
Transfers to exceptional receivers use a different local test. -/
theorem HubPlan.bright_offer (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (hn : G.Feasible N)
    (live : tint x.1 N e = true) (small : (P.litPages x.1 N e).card ≤ 2)
    (vis : P.VisiblePay T x.1 N pay) (lit : P.LitCharges T x.1 N pay e)
    (turns : P.BookTurns T x.1 N pay J) :
    P.Offer T a b e x.1 N (∑ K ∈ P.charged T N pay e, P.pagePrice a b K)
      (P.BookHybrid T x.1 N e J) := by
  by_cases busy : P.Busy T x.1 N pay e
  · have back := fun X h => R.bright_backed l ev hx px hn.1 vis turns busy (X := X) h
    obtain ⟨K,need⟩ := busy
    rcases need.2.2.2 with ⟨on,off,_⟩|⟨off,on,_⟩
    · exact R.bright_red l ev he hx px on off (R.bright_red_cap l ev he live lit vis small)
        (fun _ h => h.1.sub) back
    rw [lit.none l vis on,sum_empty]
    have avoid : P.AvoidBundle T N :=
      fun K _ => ((G.feasible_iff_avoids _).mp hn).2 K (mem_univ _)
    exact R.bright_blue l ev he hx px off on small ⟨K,need.old l off⟩ avoid
      (fun _ h => h.1.sub) back
  rw [lit.idle l vis he live busy,sum_empty]
  apply R.offer_protected l ev he hx px N (R.idle_of_free l ev he hx px live busy)
  intro X h
  apply leaf_safe (turns.leaf he busy) turns.opp h.1.sub
  rintro K ⟨hk,seen,_,_,_,_,_,_,H⟩
  exact h.1.2 K hk H.mem seen

end TriangleFree.Forest.Model

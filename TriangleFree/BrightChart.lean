-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightOffer
public import TriangleFree.RuleReport
public import TriangleFree.DarkPay

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

open Query

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
include R l ev hx px

theorem HubPlan.dark_lit (live : tint x.1 N e = true) :
    P.LitCharges T x.1 N (P.darkChoice T x.1 N) e := by
  intro K hk
  obtain ⟨sel,rfl⟩ := mem_charged.mp hk
  by_cases vis : ∀ i ∈ K.val, tint x.1 N i = true
  · obtain ⟨mem,w,u,v,c,r,z,H,hr,hz,_⟩ := mem_chords.mp sel
    exact ⟨mem_chords.mpr ⟨mem,w,u,v,c,r,z,H,hr,hz,vis _ H.mem⟩,vis⟩
  have inv := R.dark_invisible l ev hx px sel vis
  simp [tint,inv.2.2.1,inv.2.2.2.1] at live

theorem HubPlan.bright_choice (he : e ∈ P.treeEdges T) (hn : G.Feasible N)
    (live : tint x.1 N e = true) (small : (P.litPages x.1 N e).card ≤ 2)
    (turns : P.BookTurns T x.1 N (P.wordChoice T N) J) :
    P.Offer T a b e x.1 N (∑ K ∈ P.charged T N (P.darkChoice T x.1 N) e, P.pagePrice a b K)
      (P.BookHybrid T x.1 N e J) := by
  have vis := (R.wordChoice_allocates l ev hn).visible l (optimal_cap hx)
  exact R.bright_offer l ev hx px he hn live small (darkChoice_pay vis)
    (R.dark_lit l ev hx px live) (turns.congr (fun _ s _ => (darkChoice_visible s).symm))

/-- The actual completed chart supplies the page bound, assignment,
and every turn used in the ordinary live-book comparison. -/
theorem HubPlan.bright_chart {k : ℕ} {H : Graph n k}
    {ι : Fin m → Fin k} {U V : Finset (Fin n)} {B : Word k}
    {y z : Transcript n k} {A : G.StepRule ι B (P.removed T)}
    (supply : P.Supplied T B ι A) (inj : Function.Injective ι)
    (same : ∀ i, G.edge i = H.edge (ι i)) (ref : x.1 = B ∘ ι)
    (read : H.Completed B U V y z) (ok : H.Admissible B z)
    (he : e ∈ P.treeEdges T) (live : tint x.1 (reported y ∘ ι) e = true) :
    let N := reported y ∘ ι
    P.Offer T a b e x.1 N (∑ K ∈ P.charged T N (P.darkChoice T x.1 N) e, P.pagePrice a b K)
      (P.BookHybrid T x.1 N e (ChartTurn H U V y A)) := by
  apply R.bright_choice l ev hx px he (feasible_pull inj same read.feasible) live
  · rw [ref]
    exact litPages_short P same read.screens.short e
  rw [ref,P.wordChoice_chart T same B read.legal]
  exact supply.report l inj same read ok

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkChoice
public import TriangleFree.MarkAssignChart

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
include R l ev hx px

theorem HubPlan.dark_partners (alloc : P.Allocates T N (P.wordChoice T N)) :
    P.Partners T N (P.darkChoice T x.1 N) := by
  intro K h
  by_cases vis : ∀ i ∈ K.val, tint x.1 N i = true
  · rw [darkChoice,ite_eq_left vis]
    exact alloc.partners K h
  have inv := R.dark_invisible l ev hx px h vis
  exact ⟨inv.1,inv.2.1⟩

theorem HubPlan.dark_absent (miss : x.1 e = false) (off : N e = false)
    (h : K ∈ P.charged T N (P.darkChoice T x.1 N) e) :
    P.DarkCandidate T x.1 N K e := by
  obtain ⟨ch,rfl⟩ := mem_charged.mp h
  by_cases vis : ∀ i ∈ K.val, tint x.1 N i = true
  · have eq : P.darkChoice T x.1 N K = P.wordChoice T N K := ite_eq_left vis
    have mem : P.darkChoice T x.1 N K ∈ K.val := by
      have anchor := (P.anchor_mem ch).2
      rw [eq,wordChoice,pickFree]
      split
      next h => exact h.choose_spec.2.1
      exact anchor
    have sel := vis _ mem
    simp [tint,miss,off] at sel
  exact R.dark_invisible l ev hx px ch vis

theorem HubPlan.dark_confirm (ch : K ∈ P.chords T x.1) (new : K ∈ P.chords T N)
    (old : P.Allocates T x.1 t) (invis : ¬ ∀ i ∈ K.val, tint x.1 N i = true) :
    P.darkChoice T x.1 N K = t K := by
  have cand := R.dark_invisible l ev hx px new invis
  obtain ⟨_,mem,off,_⟩ := old K ch
  exact R.routed_missing l ev hx px off (mem_routed.mpr ⟨ch,mem⟩) _ cand.2.1 cand.2.2.1

end TriangleFree.Forest.Model

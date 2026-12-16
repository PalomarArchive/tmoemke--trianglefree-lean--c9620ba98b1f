-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireMirrorRead
public import TriangleFree.WireFinish

@[expose] public section

namespace TriangleFree.Graph
open Forest Stage Wiring
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {w : Vec m} {M : Word m}
    {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout G w}

theorem PricedForest.lift_ties (f : G.PricedForest M w T) (hm : G.Feasible M)
    (h : Assembly (atGraph G w T) B r rep M () D Z L) :
    let P := D.complete G
    ∃ lift : ↥(ties G.family M w) → Dual.Assignment P.gates P.arity,
      Function.Injective lift ∧ ∀ N, D.readCompiled G (lift N) = N.val ∧
        Dual.Feasible P.wires P.domain (lift N) ∧ Dual.eval (lift N) P.table = value w M := by
  obtain ⟨_,_,_,upper,make⟩ := f.compiled hm h
  have choose (N : ↥(ties G.family M w)) :
      ∃ U : D.State, Dual.Feasible (D.complete G).wires (D.complete G).domain
        ((D.complete G).encode (D.reference G N.val U)) ∧
        Dual.eval ((D.complete G).encode (D.reference G N.val U)) (D.complete G).table = value w M := by
    obtain ⟨mem,same⟩ := (mem_ties ..).mp N.property
    obtain ⟨U,_,_,ok,le⟩ := make N.val ((G.mem_family _).mp mem)
    exact ⟨U,ok,le_antisymm (upper _ ok) (same.ge.trans le)⟩
  choose U hu using choose
  exact ⟨fun N => (D.complete G).encode (D.reference G N.val (U N)),
    fun N N' eq => Subtype.ext (of_not_not fun ne => D.distinct_references G ne _ _ eq),
    fun N => ⟨D.readCompiled_reference G _ _,hu N⟩⟩

theorem page_positive (ne : T.Nonempty) : 0 < n := by
  obtain ⟨K,_⟩ := ne
  obtain ⟨i,_⟩ := K.property
  exact (G.edge i).1.pos

/-- A single closed network for the whole optimal face of a critical
objective. Both coordinates and prices survive compilation. -/
theorem Critical.wired (h : G.Critical k M w) :
    ∃ (T : Finset G.Page) (B : Stage n) (r : ℕ)
      (rep : (Model.mk (vacuous n) T w).Replacement B.model)
      (D : Panel n) (Z : D.State) (L : D.Layout G w),
      G.PricedForest M w T ∧ BookPath (atGraph G w T) B r rep ∧
      B.model.T.card + r ≤ T.card ∧ Assembly (atGraph G w T) B r rep M () D Z L ∧
      let P := D.complete G
      let x := P.encode (D.reference G M Z)
      Nonempty P.I ∧ (∀ v, Exchange (P.domain v) (P.table v)) ∧
      Dual.Feasible P.wires P.domain x ∧ Dual.eval x P.table = value w M ∧
      (∀ y, Dual.Feasible P.wires P.domain y → Dual.eval y P.table ≤ value w M) ∧
      ∃ lift : ↥(ties G.family M w) → Dual.Assignment P.gates P.arity,
        Function.Injective lift ∧ ∀ N, D.readCompiled G (lift N) = N.val ∧
          Dual.Feasible P.wires P.domain (lift N) ∧ Dual.eval (lift N) P.table = value w M := by
  obtain ⟨T,B,r,rep,ne,_,f,p,bound,_⟩ := h.book_terminal
  have hm := (G.mem_family M).mp h.best.1
  obtain ⟨D,Z,L,build⟩ := f.wire hm p
  obtain ⟨ex,ok,eq,upper,_⟩ := f.compiled hm build
  have pos := page_positive ne
  exact ⟨T,B,r,rep,D,Z,L,f,p,bound,build,(D.doubled G).close_nonempty (by omega),
    ex,ok,eq,upper,f.lift_ties hm build⟩

end TriangleFree.Graph

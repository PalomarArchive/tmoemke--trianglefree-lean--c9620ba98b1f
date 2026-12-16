-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldPrepend

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring BookPath Panel Panel.Routing
open scoped Classical
variable {n : ℕ} {A B : Stage n} {rep : A.model.Replacement B.model}
    {M : Word A.edges}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (terminal B).State} (F : Assembly.Copy A B rep D Z L Y)
    {R : A.graph.TurnRule M} {b : Books D A.edges}

theorem Books.live_first {m : ℕ} {G : Graph n m} {p : D.Pin}
    (h : (D.complete G).mate ⟨first G p.1,p.2⟩ ≠ ⟨first G p.1,p.2⟩) :
    Live D p := by
  intro inside eq
  apply h
  let a : (D.doubled G).Pin := ⟨.inl p.1,p.2⟩
  have here : (D.doubled G).outlet a = none := by
    change (D.outlet p).map (Fin.castAdd n) = none
    rw [inside]; rfl
  change (D.doubled G).closeMate ((D.doubled G).originalPin a) = _
  rw [closeMate_original,here]
  change (⟨first G (D.mate p).1,(D.mate p).2⟩ : (D.complete G).Pin) = _
  rw [eq]

theorem part_gate (h : b.Part R L id Z (univ.image rep.edge)ᶜ
    (fun i => i ∉ Set.range F.gate)) (i : D.I) (outside : i ∉ Set.range F.gate) :
    GateOK (A := A) D L M Z (F.install R b) i := by
  have fee (x) : (F.install R b).charge L M i x = b.fee M L id i x := by
    unfold charge Books.fee
    congr 1
    refine sum_congr rfl fun j _ => ?_
    change F.moveAt b i j x = _
    by_cases inJ : j ∈ Set.range F.gate
    · rw [moveAt,ite_eq_left (Or.inr inJ),h.idle i j (not_not.mpr inJ)]
    rw [moveAt,ite_eq_right (not_or.mpr ⟨outside,inJ⟩)]
  have source (j) : (F.install R b).source ⟨i,j⟩ = b.read ⟨i,j⟩ :=
    (F.at_book R b ⟨i,j⟩ outside ∅).1
  have sig (x) (j : Fin (D.cell i).width) : (F.install R b).signal x ⟨first A.graph i,j⟩ = b.gateSignal x ⟨i,j⟩ :=
    (F.at_book R b ⟨i,j⟩ outside x).2.1
  cases h.gate i outside with
  | tree reads works =>
    apply first_checked _ i (fun j => (source j).trans (reads j))
    intro x z c ok
    rw [fee,funext (sig x)]
    exact works x z c ok
  | affine p a changes score seen pays flow =>
    have reader (j) : (F.install R b).reader ⟨first A.graph i,j⟩ =
        first A.graph (b.read ⟨i,j⟩) := congrArg (first A.graph) (source j)
    constructor
    · refine .affine p a ?_ score ?_ ?_
      · intro j k ne hj hk
        exact changes j k ne (Books.live_first (p := ⟨i,j⟩) hj) (Books.live_first (p := ⟨i,k⟩) hk)
      · intro j nz
        exact (reader j).trans (congrArg (first A.graph) (seen j nz))
      rintro x ⟨z,ok,c⟩
      change (F.install R b).charge L M i x ≤
        ∑ j, p j * sign (Z i) j * |(F.install R b).signal x ⟨first A.graph i,j⟩|
      simp only [fee,sig]
      exact pays x z c ok
    obtain ⟨a,split,opp⟩ := flow
    refine ⟨a,?_,?_⟩
    · intro z ok j x c
      change ((F.install R b).charts L M).Sees ((F.install R b).reader ⟨first A.graph i,j⟩) x z at c
      rw [reader] at c
      exact (sig x j).trans (split z ok j x c)
    intro z ok j k x y c d
    change ((F.install R b).charts L M).Sees ((F.install R b).reader ⟨first A.graph i,j⟩) x z at c
    change ((F.install R b).charts L M).Sees ((F.install R b).reader ⟨first A.graph i,k⟩) y z at d
    rw [reader] at c d
    exact opp z ok j k x y c d

theorem of_part (h : b.Part R L id Z (univ.image rep.edge)ᶜ
    (fun i => i ∉ Set.range F.gate)) : F.Reduced R b := by
  refine ⟨h.links.internal,h.links.external,fun z ok i j _ _ => h.reverse z ok i j,
    ⟨fun c ok => h.stars.unit c ok,?_,?_⟩,F.part_gate h⟩
  · intro v x z c ok
    refine Eq.trans ?_ (h.stars.total c ok)
    apply sum_congr _ (fun _ _ => rfl)
    ext q; simp only [mem_filter]
  intro v x z c ok
  refine Eq.trans ?_ (h.stars.changes c ok)
  apply sum_congr _ (fun _ _ => rfl)
  ext q; simp only [mem_filter]

end TriangleFree.Forest.Stage.Assembly.Copy

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExposeOriginal
public import TriangleFree.Slack
public import TriangleFree.LiveDefects

@[expose] public section

/-!
While undoing a positive stack, the score used at every cut is the
terminal paid score. A recovered assignment maximizes this score at
each original gate, agrees on the cut and satisfies the rows already
expanded. A full projected word determines every later projection
and every later row count.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {U V : Assignment n m}
    {T : X.L.Round k} {r : Port n m}

structure Recovered (X Z : Position W D K) (U : Assignment n m) : Prop where
  peak : ∀ v, MaxWord (D v) (Z.paid v) (U v)
  wires : ∀ p : Port n m, X.B.project U p.1 p.2 = X.B.project U (X.L.wire p).1 (X.L.wire p).2
  single : ∀ g ∈ X.L.groups, ∃! p, p ∈ g ∧ X.B.project U p.1 p.2 = true
  rows : ∀ h ∈ Z.H, h ∉ X.H → ones U h = 1

theorem Aligned.recover (agree : Z.Aligned) : ∃ U, Z.Recovered Z U ∧ Z.B.project U = Z.A := by
  obtain ⟨U,peak,proj,_⟩ := Z.lift
  have eq : Z.B.project U = Z.A := funext proj
  refine ⟨U,⟨peak,?_,?_,fun h hh out => (out hh).elim⟩,eq⟩
  · intro p
    rw [eq]
    by_cases mark : Z.L.marked p
    · rw [Z.L.marked_fixed mark]
    have same := agree (.inl p)
    rw [Layout.mate,ite_eq_right mark] at same
    exact same
  intro g hg
  rw [eq]
  have same (p) (hp : p ∈ g) : Z.A p.1 p.2 = Z.c p := by
    have e := agree (.inl p)
    rw [Z.real_mate ⟨g,hg,hp⟩] at e
    exact e
  obtain ⟨p,⟨hp,on⟩,uniq⟩ := Z.now.single _ hg
  exact ⟨p,⟨hp,(same _ hp).trans on⟩,fun a h => uniq a ⟨h.1,(same _ h.1).symm.trans h.2⟩⟩

theorem Recovered.exact (h : X.Recovered Z U) (blank : X.H = ∅)
    (idProj : X.B.project U = U) (wire : X.L.wire = W.rev) :
    Feasible W D U ∧ Z.value = eval U K ∧ Dual.Exact W D K Z.H U := by
  have feas : Feasible W D U := by
    refine ⟨fun v => (h.peak v).1,fun p => ?_⟩
    have e := h.wires p
    rwa [idProj,wire] at e
  have eq := (Z.slack_iff feas).mpr ⟨h.peak,fun a ha _ => (ones_eq_one _ _).mp
    (h.rows a ha (by simp [blank]))⟩
  exact ⟨feas,eq,Z.exact_of_value feas eq⟩

theorem Stack.same_above (stack : X.Stack Y i) (same : X.B.project U = X.B.project V) :
    Y.B.project U = Y.B.project V ∧ ∀ h ∈ Y.H, h ∉ X.H → ones U h = ones V h := by
  induction stack with
  | start => exact ⟨same,fun _ h e => (e h).elim⟩
  | move _ _ ih => exact ih
  | @push _ _ P Q R _ _ step ih =>
    have eq : Q.B.project U = Q.B.project V := by
      rw [← step.projection,← step.projection,ih.1]
    refine ⟨eq,fun h hh old => ?_⟩
    rw [step.row] at hh
    rcases Finset.mem_insert.mp hh with rfl | earlier
    · have label : R.newRow P.B P.A P.c = R.fresh.image Q.B.frame.lab := by
        rw [step.labels]
        rfl
      rw [label,ones,ones]
      congr 1
      apply Finset.filter_congr
      intro t ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      have live := Q.L.live_mark step.fresh_group hp
      rw [readTest,readTest,Q.B.frame.gate p live,Q.B.frame.reads p live,Q.B.frame.reads p live]
      rw [show Q.B.f p.1 (U p.1) = Q.B.f p.1 (V p.1) from congrFun eq p.1]
    exact ih.2 h earlier old

theorem Stack.append (p : X.Stack Y i) (q : Y.Stack Z j) : X.Stack Z (i+j) := by
  induction q with
  | start => exact p
  | move _ act ih => exact .move ih act
  | push _ step ih => exact .push ih step

/-- At one gate, in a terminal maximizing fiber, reverse just one zero
site of this layer, keeping the other arguments at the cut fixed.
The input includes the singleton conditions on the entire suffix.
This is the only orientation hypothesis used below the newest layer. -/
def Reversible (X : Position W D K) (T : X.L.Round k) (Y Z : Position W D K) : Prop :=
  ∀ U, Y.Recovered Z U → ∀ v B, MaxWord (D v) (Z.paid v) B →
    Y.B.f v B = Y.B.project U v → ∀ s ∈ T.sites X.A v,
    Y.B.project U v s.i = false →
    ∃ B', MaxWord (D v) (Z.paid v) B' ∧ X.B.f v B' = flip (X.B.f v B) s.i s.j

theorem Step.fiber_before (step : X.Step T Y r) {q A c} (act : Active Y.L Y.S Y.G q A c)
    (v : Fin n) : FiberMax (D v) ((Y.refresh act).paid v) (X.B.f v) (X.layer T Y q v) := by
  have score (B : Word m) : (Y.refresh act).paid v B =
      priced K X.H X.B.π X.B.fee v B + priceScore (X.p - Y.p) v (X.B.f v B) +
        priceScore q v (T.proj X.A v (X.B.f v B)) := by
    rw [paid,(Y.refresh act).payment.full]
    change priced K Y.H Y.B.π Y.B.fee v B + priceScore q v (Y.B.f v B) = _
    rw [step.raw,step.sites]
    rfl
  constructor
  · intro B hB
    rw [score]
    exact add_le_add_left (add_le_add_left ((X.B.fiber v).bound _ hB) _) _
  intro C hC
  obtain ⟨B,hB,rfl,e⟩ := (X.B.fiber v).attained _ hC
  exact ⟨B,hB,rfl,by rw [score,e]; rfl⟩

theorem Step.reversible (step : X.Step T Y r) {q A c} (act : Active Y.L Y.S Y.G q A c)
    (path : Y.LayerPath q) (pos : (Y.refresh act).Positive) :
    X.Reversible T Y (Y.refresh act) := by
  intro U _ v B peak fixed s hs zero
  have fiber := step.fiber_before act v
  have top := (fiber.tight peak).1
  rw [← X.B.dom] at top
  have off : T.proj X.A v (X.B.f v B) s.i = false := by
    rw [← fixed,step.sites] at zero
    exact zero
  have turn := step.layer_turn act (step.references_path path) hs (pos _ (step.site_mark hs)) top off
  have h := turn.2
  rw [X.B.dom] at h
  obtain ⟨B',best,eq,_⟩ := fiber.lift h
  exact ⟨B',best,eq⟩

end TriangleFree.Search.Position

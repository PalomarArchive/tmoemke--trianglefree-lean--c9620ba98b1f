-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NoHit
public import TriangleFree.Many

@[expose] public section

/-!
A shortest hit for the search with several marks. No turn enters a
retired port. A hit at another mark would already be a crossing.
-/

namespace TriangleFree.Search
open TriangleFree.Dual

theorem Network.Walk.final_edge {P : Type*} [DecidableEq P] {N : Network P}
    {p t : P} {k : ℕ} {T : Finset P} (w : N.Walk p t k T) (start : N.Input p) :
    ∃ q, N.Input q ∧ N.edge q t := by
  induction w with
  | last e _ => exact ⟨_,start,e⟩
  | more e good _ ih => exact ih (.step start e good)

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    {n m : ℕ} {S : Domain n m} {G : Table n m 𝕂} {A : Assignment n m}
    {N : Network (Port n m)}

/-- A shortest hit at a disagreement repairs that wire. It preserves
agreement on all good wires, and changes no bad ports other than its
starting and ending ports. -/
theorem Network.Hit.repair_target (hit : N.Hit) (clear : ¬ N.Collision)
    (link : N.edge = Link S G A)
    (exchange : ∀ v, Exchange (S v) (G v)) (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (ok : ∀ z, N.ok z → A z.1 z.2 = A (N.mate z).1 (N.mate z).2)
    (zero : A N.root.1 N.root.2 = false) (retired : ∀ z, ¬ N.edge (N.mate N.root) z)
    (bad : ∀ t, N.Target t → (∃ q, N.Input q ∧ N.edge q t) →
      A t.1 t.2 ≠ A (N.mate t).1 (N.mate t).2) :
    ∃ (U : Assignment n m) (t : Port n m), (∀ v, MaxWord (S v) (G v) (U v)) ∧
      N.Target t ∧ (∃ q, N.Input q ∧ N.edge q t) ∧
      U N.root.1 N.root.2 = true ∧
      (∀ z, ¬ N.ok z → z ≠ N.root → z ≠ t → U z.1 z.2 = A z.1 z.2) ∧
      (∀ z, N.ok z → U z.1 z.2 = U (N.mate z).1 (N.mate z).2) ∧
      U t.1 t.2 = U (N.mate t).1 (N.mate t).2 := by
  obtain ⟨p,t,k,T,root,w,short⟩ := hit.shortest
  have ord := w.ordered clear (.start root) short
  obtain ⟨hp,ht,target,inner⟩ := w.ends
  have last := w.final_edge (.start root)
  have diff := bad t target last
  have first : ∃ q, N.edge p q := by
    cases w with
    | last e _ => exact ⟨_,e⟩
    | more e _ _ => exact ⟨_,e⟩
  have start : p = N.root := by
    obtain ⟨q,hq⟩ := first
    exact root.resolve_right (fun e => retired q (e ▸ hq))
  subst p
  have avoid (x : Port n m) (hx : ¬ N.ok x) (nr : x ≠ N.root) (nt : x ≠ t) : x ∉ T :=
    fun m => hx (inner x m nr nt).1
  have paired (x : Port n m) (hx : N.ok x) (m : x ∈ T) : N.mate x ∈ T :=
    (inner x m (fun e => N.bad (e ▸ hx)) (fun e => target.1 (e ▸ hx))).2
  let U : Assignment n m := fun v => toggle (A v) (slice T v)
  refine ⟨U,t,fun v => (ord.slice_link link v).tight (exchange v) (peak v),
    target,last,?_,?_,?_,?_⟩
  · simp [U,toggle,hp,zero]
  · intro z hz nr nt
    simp [U,toggle,avoid z hz nr nt]
  · intro z hz
    have together : z ∈ T ↔ N.mate z ∈ T :=
      ⟨paired z hz,fun hm => by simpa only [N.inv z] using paired _ ((N.paired z).mpr hz) hm⟩
    simp only [U,toggle,mem_slice,Prod.mk.eta,together,ok z hz]
  · have nr : N.mate t ≠ N.root := fun e => target.2
      (.inr ((N.inv t).symm.trans (congrArg N.mate e)))
    have nt : N.mate t ≠ t := fun e => diff (by rw [e])
    have off := avoid _ (mt (N.paired t).mp target.1) nr nt
    simp only [U,toggle,mem_slice,Prod.mk.eta,ht,off,ite_true,ite_false]
    exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ diff

end TriangleFree.Search

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)

/-- Without a crossing, a turn from any reached port must leave the trace. -/
theorem reached_edge_outside (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (clear : ¬ B.crossing H) {q t : Port n m} (hq : B.reached H q)
    (turn : Link B.dom H B.current q t) : B.outside t := by
  intro j
  constructor
  · rintro rfl
    exact clear ⟨q,_,hq,⟨j,.start (.inl rfl)⟩,turn⟩
  · rintro rfl
    exact B.active_retired H top j q turn.symm

/-- A shortest hit activates exactly one mark and removes an old target
fault, preserving every previously agreeing wire outside the trace. -/
theorem many_hit (ex : ∀ v, Exchange (B.dom v) (H v))
    (top : ∀ v, MaxWord (B.dom v) (H v) (B.current v))
    (clear : ¬ B.crossing H) (hit : B.hit H) :
    ∃ U : Assignment n m, (∀ v, MaxWord (B.dom v) (H v) (U v)) ∧
      (∃! i, U (B.C.left i).1 (B.C.left i).2 = true) ∧
      (∀ z, B.outside z → z ∈ faults W U → z ∈ D) ∧
      ∃ z, B.outside z ∧ z ∈ D ∧ z ∉ faults W U := by
  obtain ⟨i,hi⟩ := hit
  have alone : ¬ (B.active H i).Collision := by
    rintro ⟨p,q,hp,hq,e⟩
    exact clear ⟨p,q,⟨i,hp⟩,⟨i,hq⟩,e⟩
  have retired (z) : ¬ Link B.dom H B.current (W.rev (B.C.left i)) z := by
    obtain ⟨j,rfl⟩ := CycleOdd.next_surjective B.k i
    rw [← B.C.wire,W.inv]
    exact B.active_retired H top j z
  have outside (t) (ends : ∃ q, (B.active H i).Input q ∧ (B.active H i).edge q t) :
      B.outside t := by
    obtain ⟨q,hq,e⟩ := ends
    exact B.reached_edge_outside H top clear ⟨i,hq⟩ e
  obtain ⟨U,t,hu,target,last,root,keep,good,paid⟩ := hi.repair_target alone rfl ex top
    (fun _ hz => hz.2) (B.zero i) retired
    (fun t bad ends eq => bad.1 ⟨outside t ends,eq⟩)
  have off := outside t last
  refine ⟨U,hu,⟨i,root,?_⟩,?_,t,off,?_,?_⟩
  · intro j hj
    by_contra ne
    have eq := keep (B.C.left j) (fun h => (h.1 j).1 rfl)
      (B.C.left_inj.ne ne) (off j).1.symm
    rw [B.zero j] at eq
    exact Bool.false_ne_true (eq.symm.trans hj)
  · intro z hz fault
    apply (B.outside_faults z hz).mp
    rw [mem_faults] at fault ⊢
    exact fun eq => fault (good z ⟨hz,eq⟩)
  · exact (B.outside_faults t off).mp ((mem_faults _ _ _).mpr (fun eq => target.1 ⟨off,eq⟩))
  · exact fun hz => (mem_faults _ _ _).mp hz paid

end TriangleFree.Search.FirstCycle

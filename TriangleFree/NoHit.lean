-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Roots

@[expose] public section

/-!
A hit from a projected mark can be realized without disturbing any good
wire. The opposite endpoint of the starting wire is retired, so the walk
must start at the mark itself.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    {n m : ℕ} {S : Domain n m} {G : Table n m 𝕂} {A : Assignment n m}
    {N : Network (Port n m)}

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem Network.Ordered.slice_link {T : Finset (Port n m)}
    (ord : N.Ordered T) (link : N.edge = Link S G A)
    (v : Fin n) : OrderedTurns (S v) (G v) (A v) (slice T v) := by
  induction ord with
  | nil => simpa [slice] using (OrderedTurns.nil (S := S v) (F := G v) (X := A v))
  | @cons p q U hp hq e no _ ih =>
    rw [link] at e no
    obtain ⟨a,i⟩ := p
    obtain ⟨b,j⟩ := q
    obtain ⟨eq,turn⟩ := e
    change a = b at eq
    subst b
    by_cases h : v = a
    · subst v
      rw [show slice (insert (a,i) (insert (a,j) U)) a =
        insert i (insert j (slice U a)) by ext; simp]
      exact .cons i j (by simpa using hp) (by simpa using hq) turn
        (fun k hk other => no (a,k) ((mem_slice U a k).mp hk) ⟨rfl,other⟩) ih
    rw [show slice (insert (a,i) (insert (a,j) U)) v = slice U v by ext; simp [h]]
    exact ih

/-- Only internal wires are used at good ports. Consequently their two
ends are either both reversed or both unchanged. -/
theorem Network.Hit.realize_mark (hit : N.Hit) (clear : ¬ N.Collision)
    (link : N.edge = Link S G A)
    (exchange : ∀ v, Exchange (S v) (G v)) (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (ok : ∀ z, N.ok z → A z.1 z.2 = A (N.mate z).1 (N.mate z).2)
    (zero : A N.root.1 N.root.2 = false) (retired : ∀ z, ¬ N.edge (N.mate N.root) z) :
    ∃ U : Assignment n m, (∀ v, MaxWord (S v) (G v) (U v)) ∧ U N.root.1 N.root.2 = true ∧
      ∀ z, N.ok z → U z.1 z.2 = U (N.mate z).1 (N.mate z).2 := by
  obtain ⟨p,t,k,T,root,w,short⟩ := hit.shortest
  have ord := w.ordered clear (.start root) short
  obtain ⟨hp,_,target,inner⟩ := w.ends
  have first : ∃ q, N.edge p q := by
    cases w with
    | last e _ => exact ⟨_,e⟩
    | more e _ _ => exact ⟨_,e⟩
  have mem : N.root ∈ T := by
    obtain ⟨q,hq⟩ := first
    have e : p = N.root := root.resolve_right (fun e => retired q (e ▸ hq))
    exact e ▸ hp
  have paired (x : Port n m) (hx : N.ok x) (m : x ∈ T) : N.mate x ∈ T :=
    (inner x m (fun e => root.bad (e ▸ hx)) (fun e => target.1 (e ▸ hx))).2
  let U : Assignment n m := fun v => toggle (A v) (slice T v)
  refine ⟨U,fun v => (ord.slice_link link v).tight (exchange v) (peak v),?_,?_⟩
  · simp [U,toggle,mem,zero]
  intro z hz
  have together : z ∈ T ↔ N.mate z ∈ T :=
    ⟨paired z hz,fun hm => by simpa only [N.inv z] using paired _ ((N.paired z).mpr hz) hm⟩
  simp only [U,toggle,mem_slice,Prod.mk.eta,together,ok z hz]

end TriangleFree.Search

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

/-- The mate of each mark is retired. Thus it cannot start a walk. -/
theorem retired_mate (i : Fin B.k) (z : Port n m) :
    ¬ (B.net i).edge ((B.net i).mate (B.net i).root) z := by
  change ¬ Link B.dom B.score B.current (W.rev (B.C.left i)) z
  obtain ⟨j,rfl⟩ := CycleOdd.next_surjective B.k i
  rw [← B.C.wire,W.inv]
  exact B.retired j z

/-- A collision-free hit activates the root mark and can give faults
outside the trace only at the old targets. -/
theorem blocked (i : Fin B.k) (clear : ¬ (B.net i).Collision) (hit : (B.net i).Hit) :
    ∃ U : Assignment n m, (∀ v, MaxWord (B.dom v) (B.score v) (U v)) ∧
      U (B.C.left i).1 (B.C.left i).2 = true ∧
      ∀ z, B.outside z → z ∈ faults W U → z ∈ D := by
  obtain ⟨U,hu,root,good⟩ := hit.realize_mark clear rfl B.exchange B.peak
    (fun _ hz => hz.2) (B.zero i) (B.retired_mate i)
  refine ⟨U,hu,root,?_⟩
  intro z off fault
  apply (B.outside_faults z off).mp
  rw [mem_faults] at fault ⊢
  exact fun eq => fault (good z ⟨off,eq⟩)

end TriangleFree.Search.FirstCycle

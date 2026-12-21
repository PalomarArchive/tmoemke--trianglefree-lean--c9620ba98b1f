-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedOracle
public import TriangleFree.CountedRun

@[expose] public section

namespace TriangleFree
namespace Counted
variable {m : ℕ}

theorem scan_read (P : Call m → Prop) (M : Word m) (v : ℚ)
    (a b : Finset (Fin m) → Bool) (agree : ∀ Z, P (.faceLP M v Z) → a Z = b Z)
    (xs : List (Fin m)) (Z : Finset (Fin m)) (log : List (Call m))
    (h : ∀ c ∈ (scan M v a xs Z log).2, P c) :
    (∀ c ∈ log, P c) ∧ scan M v a xs Z log = scan M v b xs Z log := by
  induction xs generalizing Z log with
  | nil => exact ⟨h,rfl⟩
  | cons i xs ih =>
    rw [scan] at h
    obtain ⟨prev,eq⟩ := ih _ _ h
    refine ⟨fun c hc => prev c (List.mem_cons_of_mem _ hc), ?_⟩
    rw [scan,scan]
    dsimp only
    rw [← agree (insert i Z) (prev _ List.mem_cons_self)]
    exact eq

theorem untilFixed_read (P : Call m → Prop) (a b : Solver m)
    (agree : ∀ x log, (∀ c ∈ (update a x log).2, P c) →
      (∀ c ∈ log, P c) ∧ update a x log = update b x log)
    (k : ℕ) (x : Vector Bool m) (log : List (Call m))
    (h : ∀ c ∈ (untilFixed a k x log).2, P c) :
    (∀ c ∈ log, P c) ∧ untilFixed a k x log = untilFixed b k x log := by
  induction k generalizing x log with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [untilFixed] at h
    by_cases fixed : (update a x log).1 = x
    · simp only [ite_eq_left fixed] at h
      obtain ⟨prev,eq⟩ := agree x log h
      exact ⟨prev,by simp only [untilFixed,← eq,ite_eq_left fixed]⟩
    simp only [ite_eq_right fixed] at h
    obtain ⟨mem,recEq⟩ := ih _ _ h
    obtain ⟨prev,eq⟩ := agree x log mem
    refine ⟨prev,?_⟩
    rw [untilFixed,untilFixed,← eq]
    simp only [ite_eq_right fixed]
    exact recEq

end Counted

namespace Graph
variable {n m d r : ℕ} (G : Graph n m) (L : Word m → Lift m d r)
  (w : Vec m) (a b : Oracle)

def AgreeOnCall : Counted.Call m → Prop
  | .sectionLP M =>
      a.max (G.normalLP M (L M) w) = b.max (G.normalLP M (L M) w)
  | .faceLP M v Z =>
      a.check (G.faceLP M (L M) w v Z) = b.check (G.faceLP M (L M) w v Z)

theorem read_update (x : Vector Bool m) (log : List (Counted.Call m))
    (h : ∀ c ∈ (Counted.update (fun X => G.oracleReply a X (L X) w) x log).2,
      G.AgreeOnCall L w a b c) :
    (∀ c ∈ log, G.AgreeOnCall L w a b c) ∧
      Counted.update (fun X => G.oracleReply a X (L X) w) x log =
      Counted.update (fun X => G.oracleReply b X (L X) w) x log := by
  let M := x.get
  let log' := Counted.Call.sectionLP M :: log
  let act (o : Oracle) (opt : Option ℚ) := Counted.next M log'
    (opt.map fun v => (v, fun Z => o.check (G.faceLP M (L M) w v Z)))
  let A := G.normalLP M (L M) w
  have aux (opt : Option ℚ)
      (h : ∀ c ∈ (act a opt).2, G.AgreeOnCall L w a b c) :
      (∀ c ∈ log', G.AgreeOnCall L w a b c) ∧ act a opt = act b opt := by
    cases opt with
    | none => exact ⟨h,rfl⟩
    | some v =>
      by_cases pos : 0 < v
      · simp only [act,Option.map_some,Counted.next,ite_eq_left pos] at h ⊢
        obtain ⟨prev,eq⟩ := Counted.scan_read (G.AgreeOnCall L w a b) M v
          (fun Z => a.check (G.faceLP M (L M) w v Z))
          (fun Z => b.check (G.faceLP M (L M) w v Z)) (fun _ hg => hg) _ _ _ h
        exact ⟨prev,by rw [eq]⟩
      simp only [act,Option.map_some,Counted.next,ite_eq_right pos] at h ⊢
      exact ⟨h,trivial⟩
  obtain ⟨prev,eq⟩ := aux (a.max A) h
  have val : a.max A = b.max A := prev _ List.mem_cons_self
  exact ⟨fun c hc => prev c (List.mem_cons_of_mem _ hc),eq.trans (congrArg (act b) val)⟩

end Graph
end TriangleFree

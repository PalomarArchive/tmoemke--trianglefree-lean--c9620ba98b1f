-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.RealOptimization
public import StrongFace.FaceRealAdd

/-!
# Resource bounds for the graph requests and real computations

Compile a sign test into a two-register addition program. Charge one
instruction for its final comparison. Charge each optimization request
the uniform time bound of the fixed bit machine. Record both sorts of
requests in the order of the execution, including the initial feasibility
query and the final optimizer call.
-/
@[expose] public section
namespace StrongFace

variable {n m : ℕ}

inductive Event (m : ℕ) where
  | price (p : Z m)
  | form (z : Z m)

def block (qs : Fin m → Bool → Z m) : List (Event m) :=
  (List.ofFn fun i => Event.price (qs i false)) ++
  (List.ofFn fun i => Event.price (qs i true))

def Mixed.trace (O : Z m → Z m) (g : Z m → Bool) : Mixed m → List (Event m)
  | .done _ => []
  | .ask r k => Event.price r :: (k (O r)).trace O g
  | .batch qs k => block qs ++ (k (fun j s => O (qs j s))).trace O g
  | .sign r k => Event.form r :: (k (g r)).trace O g

def Event.bounded (B : ℤ) : Event m → Prop
  | .price p | .form p => Bdd p B

def Event.isPrice : Event m → Bool
  | .price _ => true
  | .form _ => false

def prices (xs : List (Event m)) := (xs.filter Event.isPrice).length
def signs (xs : List (Event m)) := (xs.filter (fun x => !x.isPrice)).length

def Within (B : ℤ) (q t : ℕ) (xs : List (Event m)) : Prop :=
  (∀ a ∈ xs, a.bounded B) ∧ prices xs ≤ q ∧ signs xs ≤ t

theorem Within.append {B : ℤ} {q t u v : ℕ} {xs ys : List (Event m)}
    (hx : Within B q t xs) (hy : Within B u v ys) : Within B (q+u) (t+v) (xs++ys) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hx.1 a) (hy.1 a)
  · simpa only [prices,List.filter_append,List.length_append] using Nat.add_le_add hx.2.1 hy.2.1
  · simpa only [signs,List.filter_append,List.length_append] using Nat.add_le_add hx.2.2 hy.2.2

theorem Within.one {B : ℤ} {r : Z m} (hr : Bdd r B) :
    Within B 1 0 [.price r] := by
  refine ⟨?_, by rfl, by rfl⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact hr

theorem Within.test {B : ℤ} {r : Z m} (hr : Bdd r B) :
    Within B 0 1 [.form r] := by
  refine ⟨?_, by rfl, by rfl⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact hr

theorem Within.row {B : ℤ} {qs : Fin m → Z m} (h : ∀ i, Bdd (qs i) B) :
    Within B m 0 (List.ofFn fun i => Event.price (qs i)) := by
  let l := List.ofFn fun i => Event.price (qs i)
  have he (a) (ha : a ∈ l) : a.isPrice = true ∧ a.bounded B := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨rfl,h i⟩
  refine ⟨fun a ha => (he a ha).2,?_,?_⟩
  · exact (List.length_filter_le _ _).trans (by simp)
  · change (l.filter _).length ≤ 0
    rw [List.filter_eq_nil_iff.mpr (fun a ha => by simp [(he a ha).1])]
    exact le_rfl

theorem Mixed.Safe.trace {O : Z m → Z m} {g : Z m → Bool} {B : ℤ}
    {p : Mixed m} {q t : ℕ} (h : p.Safe O g B q t) :
    Within B q t (p.trace O g) := by
  induction p generalizing q t with
  | done => exact ⟨by simp [Mixed.trace], Nat.zero_le _, Nat.zero_le _⟩
  | ask r k ih =>
    rw [Mixed.Safe] at h
    have hc := (Within.one h.1).append (ih _ h.2.2)
    rwa [Nat.add_sub_of_le h.2.1, Nat.zero_add] at hc
  | sign r k ih =>
    rw [Mixed.Safe] at h
    have hc := (Within.test h.1).append (ih _ h.2.2)
    rwa [Nat.add_sub_of_le h.2.1, Nat.zero_add] at hc
  | batch qs k ih =>
    rw [Mixed.Safe] at h
    have ht : Within B (2*m) 0 (block qs) := by
      rw [two_mul]
      exact (Within.row (fun i => h.1 i false)).append (Within.row (fun i => h.1 i true))
    have hc := ht.append (ih _ h.2.2)
    rwa [Nat.add_sub_of_le h.2.1, Nat.zero_add] at hc

noncomputable def schedule (edge : Fin m → Fin n × Fin n) (mode : Bool)
    (w : R m) : List (Event m) :=
  if mode = true ∧ Graph.call edge mode 0 = [false] then [.price 0]
  else
    let O := Graph.oracle edge mode
    [.price 0] ++ (controller m).trace O (signOracle w) ++ [.price (expose O w)]

theorem request_bounds (edge : Fin m → Fin n × Fin n)
    (ho : ∀ i, (edge i).1 < (edge i).2) (hs : Function.Injective edge)
    (mode : Bool) (w : R m) :
    Within (2 ^ exponent m) (optCalls m + 2) (signCalls m) (schedule edge mode w) := by
  have hz : Bdd (0 : Z m) (2^exponent m) := fun _ => by simp
  rw [schedule]
  split
  · have h := Within.one hz
    exact ⟨h.1, h.2.1.trans (by omega), h.2.2.trans (Nat.zero_le _)⟩
  · rename_i h
    have hn := not_not.mp (mt (Graph.zero_failure_iff edge ho hs mode).mpr h)
    obtain ⟨safe,bd,_⟩ := graph_exposure edge ho hs mode w hn
    have result := ((Within.one hz).append safe.trace).append (Within.one bd)
    rwa [Nat.zero_add, Nat.add_zero, show 1+optCalls m+1 = optCalls m+2 by omega] at result

noncomputable def Event.realWork (w : R m) : Event m → ℕ
  | .price _ => 0
  | .form z => (evalSign w z).2

theorem realWork_bound (w : R m) {d : ℕ} {xs : List (Event m)}
    (hb : ∀ a ∈ xs, a.bounded (2^d)) :
    (xs.map (Event.realWork w)).sum ≤ signs xs * (m * (2*d+4) + 1) := by
  induction xs with
  | nil => simp [signs]
  | cons a xs ih =>
    have h := ih (fun b h => hb b (List.mem_cons_of_mem _ h))
    have ha := hb a List.mem_cons_self
    cases a with
    | price z =>
      simpa only [List.map_cons, List.sum_cons, Event.realWork, Nat.zero_add, signs,
        List.filter_cons, Event.isPrice, Bool.not_true, Bool.false_eq_true, ite_false] using h
    | form z =>
      have hz := evalSign_steps w (z := z) (d := d) ha
      rw [List.map_cons, List.sum_cons, Event.realWork]
      have hlen : signs (Event.form z :: xs) = signs xs + 1 := by simp [signs,Event.isPrice]
      rw [hlen,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add h hz

/-- Every sign instruction can be realized with only the original input,
two real work registers, addition, subtraction and comparison with zero.
The number of elementary real instructions is polynomial in m. -/
theorem graph_real_work (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : R m) :
    optimizeWith e mode (fun z => (evalSign w z).1) = optimize e mode w ∧
    ((schedule e mode w).map (Event.realWork w)).sum ≤
      signCalls m * (m * (2 * exponent m + 4) + 1) := by
  have hc := request_bounds e ho hs mode w
  refine ⟨?_,(realWork_bound w hc.1).trans (Nat.mul_le_mul_right _ hc.2.2)⟩
  rw [funext (evalSign_spec w)]
  rfl

/-- On every actual execution all real register values are linear forms
in the input with polynomial-length integer coefficients. -/
theorem graph_registers (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : R m) {z : Z m} (hz : Event.form z ∈ schedule e mode w)
    {p q : List (AddMachine.Op m)} (hp : AddMachine.program z = p ++ q) :
    ∃ a b, Bdd a (2^exponent m) ∧ Bdd b (2^exponent m) ∧
      AddMachine.exec w (0,0) p = (val w a, val w b) := by
  have h := (request_bounds e ho hs mode w).1 _ hz
  exact AddMachine.prefix_bound (z := z) h (by positivity) w hp

def eventBudget (n m C D : ℕ) :=
  (optCalls m + 2) * (C * (n + m + m * (exponent m + 3) + 1)^D) +
  signCalls m * (m * (2 * exponent m + 4) + 1)

/-- One machine for all graphs, both tasks, and every real objective.
The last inequality accounts for the time allowed to all price requests
and all real instructions. The discrete work between requests is described
separately in the accompanying analysis. -/
theorem exact_real_reduction :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      ∀ {n m : ℕ} (e : Fin m → Fin n × Fin n),
        (∀ i, (e i).1 < (e i).2) → Function.Injective e →
        ∀ (mode : Bool) (w : R m),
          let y := optimizeWith e mode (fun z => (evalSign w z).1)
          let xs := schedule e mode w
          let L := n + m + m * (exponent m + 3) + 1
          ((∃ X, y = Graph.output mode X ∧ Graph.legal e mode X ∧
            ∀ Y, Graph.legal e mode Y →
              TriangleFreePublication.realValue w Y ≤ TriangleFreePublication.realValue w X) ∨
            (mode = true ∧ y = [false] ∧ ¬ ∃ X, Graph.legal e mode X)) ∧
          Within (2^exponent m) (optCalls m+2) (signCalls m) xs ∧
          (∀ p, Event.price p ∈ xs →
            (Graph.request e mode p).length ≤ 3 * L^2 ∧
            tm.ComputesTidilyInTimeAndSpace (Graph.request e mode p) (Graph.call e mode p)
              (C * L^D) (C * L^D)) ∧
          prices xs * (C * L^D) + (xs.map (Event.realWork w)).sum ≤ eventBudget n m C D := by
  obtain ⟨k,c,d,Q,hq,tm,run⟩ := graph_machine
  refine ⟨k,c,d,Q,hq,tm,?_⟩
  intro n m e ho hs mode w
  have hc := request_bounds e ho hs mode w
  obtain ⟨hy,hr⟩ := graph_real_work e ho hs mode w
  refine ⟨?_,hc,fun p hp => run e ho hs mode p (hc.1 _ hp),?_⟩
  · rw [hy]
    exact Graph.answer_spec e ho hs expose expose_spec mode w
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ hc.2.1) hr

end StrongFace

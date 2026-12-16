-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpStream
public import TriangleFree.CountedCode

@[expose] public section

/-! The two LP operations can use one function on bit strings. Requests
and replies have unambiguous end points. No arbitrary-precision object
is passed to the function other than through the encoded list. -/
namespace TriangleFree
abbrev Service := List Bool → List Bool

namespace Service
variable (s : Service)

/-- A maximization query with no finite answer (unbounded above) puts
no condition on the service. Infeasibility has its own reply. -/
structure ExactLP : Prop where
  maximum : ∀ {p r} (A : Lp p r), (∃ v, A.Answers v) →
    ∃ v, A.Answers v ∧ s (false :: A.encode) = maxCode v
  decision : ∀ {p r} (A : Lp p r),
    ∃ b : Bool, (b = true ↔ A.Feasible) ∧ s (true :: A.encode) = [b]

def oracle : Oracle where
  max := fun A => match readMaxCode (s (false :: A.encode)) with
    | some (v,[]) => v
    | _ => none
  check := fun A => s (true :: A.encode) == [true]

variable {s}

theorem exact_max (h : ExactLP s) {p r : ℕ} (A : Lp p r) (ha : ∃ v, A.Answers v) :
    A.Answers ((oracle s).max A) ∧ s (false :: A.encode) = maxCode ((oracle s).max A) := by
  obtain ⟨v,hv,eq⟩ := h.maximum A ha
  have read : readMaxCode (maxCode v) = some (v,[]) := by
    simpa only [List.append_nil] using readMaxCode_append v []
  have e : (oracle s).max A = v := by simp only [oracle,eq,read]
  rw [e]
  exact ⟨hv,eq⟩

theorem exact_check (h : ExactLP s) {p r : ℕ} (A : Lp p r) :
    ((oracle s).check A = true ↔ A.Feasible) ∧ s (true :: A.encode) = [(oracle s).check A] := by
  obtain ⟨b,hb,eq⟩ := h.decision A
  have e : (oracle s).check A = b := by cases b <;> simp [oracle,eq]
  rw [e]
  exact ⟨hb,eq⟩

theorem sound (h : ExactLP s) : (oracle s).Sound :=
  ⟨fun A ha => (exact_max h A ha).1,fun A => (exact_check h A).1⟩

/-- Turn any exact rational LP routine into the specified service. -/
def serve (o : Oracle) : Service
  | [] => []
  | tag :: msg => match Lp.decode msg with
    | some (⟨_,_,A⟩,[]) => if tag then [o.check A] else maxCode (o.max A)
    | _ => []

theorem serve_exact {o : Oracle} (ok : o.Sound) : ExactLP (serve o) := by
  constructor
  · intro p r A ha
    exact ⟨_,ok.max A ha,by simp [serve,Lp.decode_encode]⟩
  intro p r A
  exact ⟨_,ok.check A,by simp [serve,Lp.decode_encode]⟩

theorem exists_exact : ∃ s, ExactLP s := by
  obtain ⟨o,ok⟩ := Oracle.exists_sound
  exact ⟨serve o,serve_exact ok⟩

end Service
end TriangleFree

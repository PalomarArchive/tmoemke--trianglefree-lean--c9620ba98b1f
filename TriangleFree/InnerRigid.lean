-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleRead
public import TriangleFree.DoubleEncode
public import TriangleFree.QueryPoint
public import TriangleFree.VisibleBase

@[expose] public section

/-! Querying a vertex reveals every incident edge of the first matching. -/
namespace TriangleFree.Graph
open DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

def innerQuery (s : Finset (Fin n × Star m)) (v : Fin n) : Prop := ∃ a, (v,a) ∈ s

def innerTouch (s : Finset (Fin n × Star m)) (e : Fin m) : Prop :=
  innerQuery s (G.edge e).1 ∨ innerQuery s (G.edge e).2

noncomputable def innerView (s : Finset (Fin n × Star m)) (X : Word m) : Word m :=
  fun e => if G.innerTouch s e then X e else false

variable {s : Finset (Fin n × Star m)}

theorem innerView_reported {B : DoubleWord n m} (hB : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3) (r : Query.Reports (G.encodeStar hB tags) s) :
    reported s = G.innerView s (first B) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [reported_iff]
  have mem (v a) (ha : (v,a) ∈ s) :
      i ∈ a.1.val ↔ ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ first B i = true := by
    rw [← r _ _ ha]
    exact G.mem_starEdges _ _ _
  constructor
  · rintro ⟨v,a,ha,hi⟩
    obtain ⟨inc,sel⟩ := (mem v a ha).mp hi
    have t : G.innerTouch s i := by
      rcases inc with rfl | rfl
      · exact .inl ⟨a,ha⟩
      · exact .inr ⟨a,ha⟩
    simpa [innerView,t] using sel
  · intro h
    by_cases t : G.innerTouch s i
    · simp only [innerView,t,ite_true] at h
      rcases t with ⟨a,ha⟩ | ⟨a,ha⟩
      · exact ⟨_,a,ha,(mem _ _ ha).mpr ⟨.inl rfl,h⟩⟩
      · exact ⟨_,a,ha,(mem _ _ ha).mpr ⟨.inr rfl,h⟩⟩
    · simp [innerView,t] at h

end TriangleFree.Graph

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpRows

@[expose] public section

namespace TriangleFree

namespace Graph
variable {n m d r : ℕ} (G : Graph n m)

theorem normal_projects (M : Word m) (L : Lift m d r) (w y : Vec m) :
    (∃ z, (G.normalLP M L w).Holds (Fin.append y z)) ↔
      G.cone M L y ∧ dot (sign M) y = 1 := by
  simp only [normal_holds,cone,Lift.Projects]
  exact ⟨fun ⟨z,⟨hz,hy⟩,h⟩ => ⟨⟨hy,z,hz⟩,h⟩, fun ⟨⟨hy,z,hz⟩,h⟩ => ⟨z,⟨hz,hy⟩,h⟩⟩

theorem normal_feasible (M : Word m) (L : Lift m d r) (w : Vec m) :
    (G.normalLP M L w).Feasible ↔ ∃ y, G.cone M L y ∧ dot (sign M) y = 1 := by
  constructor
  · rintro ⟨Y,h⟩
    obtain ⟨y,z,rfl⟩ := Lp.split Y
    exact ⟨y,(G.normal_projects M L w y).mp ⟨z,h⟩⟩
  rintro ⟨y,h⟩
  obtain ⟨z,hz⟩ := (G.normal_projects M L w y).mpr h
  exact ⟨_,hz⟩

theorem normal_answers (M : Word m) (L : Lift m d r) (w : Vec m) (v : ℚ) :
    (G.normalLP M L w).Answers (some v) ↔
      Upper M (G.cone M L) w v ∧ ∃ y, OnFace M (G.cone M L) w v y := by
  rw [Lp.Answers]
  constructor
  · rintro ⟨bound,Y,hY,hv⟩
    obtain ⟨y,z,rfl⟩ := Lp.split Y
    obtain ⟨hy,hm⟩ := (G.normal_projects M L w y).mp ⟨z,hY⟩
    rw [normal_obj] at hv
    refine ⟨?_,y,hy,hm,hv⟩
    intro x hx h1
    obtain ⟨a,ha⟩ := (G.normal_projects M L w x).mpr ⟨hx,h1⟩
    rw [← G.normal_obj M L w x a]
    exact bound _ ha
  rintro ⟨bound,y,hy,hm,hv⟩
  obtain ⟨z,hz⟩ := (G.normal_projects M L w y).mpr ⟨hy,hm⟩
  refine ⟨?_,_,hz,(G.normal_obj M L w y z).trans hv⟩
  intro X hX
  obtain ⟨x,a,rfl⟩ := Lp.split X
  obtain ⟨hx,h1⟩ := (G.normal_projects M L w x).mp ⟨a,hX⟩
  rw [normal_obj]
  exact bound _ hx h1

theorem face_feasible (M : Word m) (L : Lift m d r) (w : Vec m) (v : ℚ) (Z : Finset (Fin m)) :
    (G.faceLP M L w v Z).Feasible ↔ ZeroFeasible M (G.cone M L) w v Z := by
  constructor
  · rintro ⟨Y,h⟩
    obtain ⟨y,z,rfl⟩ := Lp.split Y
    obtain ⟨hz,hv,h0⟩ := (G.face_holds M L w v Z y z).mp h
    obtain ⟨hy,hm⟩ := (G.normal_projects M L w y).mp ⟨z,hz⟩
    exact ⟨y,⟨hy,hm,hv⟩,h0⟩
  rintro ⟨y,⟨hy,hm,hv⟩,h0⟩
  obtain ⟨z,hz⟩ := (G.normal_projects M L w y).mpr ⟨hy,hm⟩
  exact ⟨_,(G.face_holds M L w v Z y z).mpr ⟨hz,hv,h0⟩⟩

/-- The two kinds of concrete LP calls exactly implement the abstract
reply specification. The equivalence holds for arbitrary lifts, before
any claim of exactness of their projected cone. -/
theorem lp_correct_iff (M : Word m) (L : Lift m d r) (w : Vec m) (v : Option ℚ)
    (ask : ℚ → Finset (Fin m) → Bool) :
    Correct M (G.cone M L) w (v.map (fun t => (t,ask t))) ↔
      (G.normalLP M L w).Answers v ∧
        ∀ t, v = some t → 0 < t → ∀ Z, ask t Z = true ↔ (G.faceLP M L w t Z).Feasible := by
  cases v with
  | none => simp [Correct,Lp.Answers,normal_feasible]
  | some t => simp [Correct,normal_answers,face_feasible,and_assoc]

theorem lp_correct (M : Word m) (L : Lift m d r) (w : Vec m) {v : Option ℚ}
    (h : (G.normalLP M L w).Answers v) (ask : ℚ → Finset (Fin m) → Bool)
    (ok : ∀ t, v = some t → 0 < t → ∀ Z, ask t Z = true ↔ (G.faceLP M L w t Z).Feasible) :
    Correct M (G.cone M L) w (v.map (fun t => (t,ask t))) :=
  (G.lp_correct_iff M L w v ask).mpr ⟨h,ok⟩

end Graph

end TriangleFree

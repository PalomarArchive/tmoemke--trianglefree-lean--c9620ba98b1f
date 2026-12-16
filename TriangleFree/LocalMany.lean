-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalShape

@[expose] public section

/-! Recording all the disjoint visits at a gate. -/
namespace TriangleFree.Search.Position.GateTrack

variable {m : ℕ}

def across (t : GateTrack m) (f : Word m → Word m) : List (ParitySite m) → GateTrack m
  | [] => t
  | s::L => across (t.push s (key f s)) (s.project ∘ f) L

theorem across_key {s r : ParitySite m} (apart : s.Apart r) (f : Word m → Word m) :
    key (s.project ∘ f) r = key f r := by
  obtain ⟨a,b,c,d⟩ := apart
  simp only [key,Function.comp_apply,r.mark,s.outside _ a.symm c.symm,
    s.outside _ b.symm d.symm]

theorem across_has (t : GateTrack m) (f : Word m → Word m) (L : List (ParitySite m))
    (pair : L.Pairwise ParitySite.Apart) (p : GateKey m) :
    (t.across f L).Has p ↔ t.Has p ∨ ∃ s ∈ L, p = key f s := by
  induction L generalizing t f with
  | nil => simp [across]
  | cons s L ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp pair
    rw [across,ih _ _ tail]
    constructor
    · rintro (⟨i,z,(⟨_,eq,_⟩|⟨j,w,ok,_⟩)⟩ | ⟨r,h,eq⟩)
      · exact .inr ⟨_,List.mem_cons_self,eq⟩
      · exact .inl ⟨j,w,ok⟩
      exact .inr ⟨_,List.mem_cons_of_mem _ h,eq.trans (across_key (front r h) _)⟩
    rintro (⟨i,z,h⟩|⟨r,hr,rfl⟩)
    · exact .inl ⟨_,_,.inr ⟨_,_,h,rfl,rfl⟩⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl ⟨_,_,.inl ⟨rfl,rfl,rfl⟩⟩
    exact .inr ⟨_,hr,(across_key (front r hr) _).symm⟩

theorem across_cases (t : GateTrack m) (f : Word m → Word m) (L : List (ParitySite m))
    (pair : L.Pairwise ParitySite.Apart) {i p z} (hp : t.across f L i p z) :
    (∃ s ∈ L, i = s.i ∧ p = key f s ∧ z = fun U => p.2 U = false) ∨
    (∃ j w, t j p w ∧ ((i = j ∧ z = w ∧ ∀ s ∈ L, j ≠ s.i ∧ j ≠ s.j) ∨
      (∃ s ∈ L, (j = s.i ∨ j = s.j) ∧ i = s.i ∧
        z = fun U => w U ∧ (key f s).2 U = false))) := by
  induction L generalizing t f with
  | nil => exact .inr ⟨_,_,hp,.inl ⟨rfl,rfl,by simp⟩⟩
  | cons s L ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp pair
    rcases ih _ _ tail hp with ⟨r,hr,eq,val,zero⟩ | ⟨j,w,live,after⟩
    · exact .inl ⟨_,List.mem_cons_of_mem _ hr,eq,val.trans (across_key (front _ hr) _),zero⟩
    have old (eq : j = s.i) : i = s.i ∧ z = w := by
      rcases after with ⟨a,b,_⟩|⟨r,hr,e,_⟩
      · exact ⟨a.trans eq,b⟩
      exact (not_or.mpr (show s.i ≠ r.i ∧ s.i ≠ r.j from
        ⟨(front r hr).1,(front r hr).2.1⟩) (eq ▸ e)).elim
    rcases live with ⟨eq,rfl,rfl⟩|⟨k,u,ok,rfl,rfl⟩
    · exact .inl ⟨_,List.mem_cons_self,(old eq).1,rfl,(old eq).2⟩
    refine .inr ⟨k,u,ok,?_⟩
    by_cases hit : k = s.i ∨ k = s.j
    · obtain ⟨a,b⟩ := old (ite_eq_left hit)
      exact .inr ⟨_,List.mem_cons_self,hit,a,b.trans (ite_eq_left hit)⟩
    simp only [up,extend,hit,↓reduceIte] at after
    rcases after with ⟨eq,eq',clear⟩ | ⟨r,hr,e,eq,eq'⟩
    · refine .inl ⟨eq,eq',?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact not_or.mp hit
      exact clear r h
    rw [across_key (front r hr)] at eq'
    exact .inr ⟨_,List.mem_cons_of_mem _ hr,e,eq,eq'⟩

end TriangleFree.Search.Position.GateTrack

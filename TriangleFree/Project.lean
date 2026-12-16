-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Round
public import TriangleFree.Link
public import TriangleFree.FirstProjection

@[expose] public section

/-!
Project the real visits of a trace separately at each gate.
A visit to a center has no children at a real gate and contributes
no site. Its surviving marks retain their old coordinates.
-/

namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

noncomputable section

variable {n m k : ℕ} {L : Layout (Port n m)} (T : L.Round k)
    (A : Assignment n m) (S : Domain n m) (G : Table n m ℝ)

/-- Indices of visits with two real arguments at v. -/
abbrev AtVisit (v : Fin n) :=
  {j : Fin k // ∃ z : Fin m × Fin m,
    T.C.left j = .inl (v,z.1) ∧ T.C.right j = .inl (v,z.2)}

def site (v : Fin n) (j : T.AtVisit v) : ParitySite m where
  i := j.property.choose.1
  j := j.property.choose.2
  distinct e := by
    obtain ⟨hl,hr⟩ := j.property.choose_spec
    exact T.C.separate j.val j.val (hl.trans
      ((congrArg (fun l => (Sum.inl (v,l) : Port n m ⊕ Port n m)) e).trans hr.symm))
  reference := xor (A v j.property.choose.1) (A v j.property.choose.2)

theorem coords (v : Fin n) (j : T.AtVisit v) :
    T.C.left j.val = .inl (v,(T.site A v j).i) ∧
    T.C.right j.val = .inl (v,(T.site A v j).j) :=
  j.property.choose_spec

def sites (v : Fin n) : List (ParitySite m) :=
  (Finset.univ : Finset (T.AtVisit v)).toList.map (T.site A v)

theorem mem_sites {v : Fin n} {s : ParitySite m} (hs : s ∈ T.sites A v) :
    ∃ j, T.C.left j = .inl (v,s.i) ∧ T.C.right j = .inl (v,s.j) ∧
      s.reference = xor (A v s.i) (A v s.j) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl,hr⟩ := T.coords A v j
  exact ⟨j.val,hl,hr,rfl⟩

theorem sites_pairwise (v : Fin n) :
    (T.sites A v).Pairwise ParitySite.Apart := by
  unfold sites
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _))
  intro j t ne
  obtain ⟨jl,jr⟩ := T.coords A v j
  obtain ⟨tl,tr⟩ := T.coords A v t
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    exact ne (Subtype.ext (T.C.left_inj (by rw [jl,tl,eq])))
  · intro eq
    exact T.C.separate j.val t.val (by rw [jl,tr,eq])
  · intro eq
    exact T.C.separate t.val j.val (by rw [tl,jr,eq])
  · intro eq
    exact ne (Subtype.ext (T.C.right_inj (by rw [jr,tr,eq])))

def proj (v : Fin n) : Word m → Word m :=
  ParitySites.project (T.sites A v)

def project (Y : Assignment n m) : Assignment n m :=
  fun v => T.proj A v (Y v)

theorem simultaneous (X : Word m) (j : Fin k) {v : Fin n} {l r : Fin m}
    (hl : T.C.left j = .inl (v,l)) (hr : T.C.right j = .inl (v,r)) :
    T.proj A v X l = xor (xor (A v l) (A v r)) (xor (X l) (X r)) ∧
    T.proj A v X r = false := by
  let t : T.AtVisit v := ⟨j,(l,r),hl,hr⟩
  let s := T.site A v t
  have hs : s ∈ T.sites A v := List.mem_map.mpr ⟨t,by simp,rfl⟩
  obtain ⟨a,b⟩ := T.coords A v t
  have h₁ : s.i = l := congrArg Prod.snd (Sum.inl.inj (a.symm.trans hl))
  have h₂ : s.j = r := congrArg Prod.snd (Sum.inl.inj (b.symm.trans hr))
  rw [← h₁,← h₂]
  exact ParitySites.simultaneous (T.sites_pairwise A v) X s hs

theorem project_pair
    (atGate : ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q → p.1 = q.1)
    (Y : Assignment n m) (j : Fin k) {p q : Port n m}
    (hl : T.C.left j = .inl p) (hr : T.C.right j = .inl q) :
    T.project A Y p.1 p.2 =
      xor (xor (A p.1 p.2) (A q.1 q.2)) (xor (Y p.1 p.2) (Y q.1 q.2)) ∧
    T.project A Y q.1 q.2 = false := by
  obtain ⟨v,l⟩ := p
  obtain ⟨w,r⟩ := q
  have eq : v = w := atGate j _ _ hl hr
  subst w
  exact T.simultaneous A (Y v) j hl hr

theorem mark_zero
    (atGate : ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q → p.1 = q.1)
    (j : Fin k) {p q : Port n m}
    (hl : T.C.left j = .inl p) (hr : T.C.right j = .inl q) :
    T.project A A p.1 p.2 = false := by
  rw [(T.project_pair A atGate A j hl hr).1,Bool.xor_self]

theorem project_outside (Y : Assignment n m) (p : Port n m)
    (off : T.away p) :
    T.project A Y p.1 p.2 = Y p.1 p.2 := by
  apply ParitySites.outside
  intro s hs
  obtain ⟨j,hl,hr,_⟩ := T.mem_sites A hs
  exact ⟨fun e => (off j).1 (by rw [hl,← e]),
    fun e => (off j).2 (by rw [hr,← e])⟩

def dom : Domain n m := fun v => (S v).image (T.proj A v)

def score : Table n m ℝ :=
  fun v => ParitySites.score (T.sites A v) (S v) (G v)

theorem fiber (v : Fin n) :
    FiberMax (S v) (G v) (T.proj A v) (T.score A S G v) :=
  ParitySites.fiber _ _ _

theorem exchange (ex : ∀ v, Exchange (S v) (G v)) (v : Fin n) :
    Exchange (T.dom A S v) (T.score A S G v) :=
  ParitySites.exchange _ (ex v)

theorem tight (hu : ∀ v, MaxWord (S v) (G v) (A v)) (v : Fin n) :
    MaxWord (T.dom A S v) (T.score A S G v) (T.project A A v) ∧
    T.score A S G v (T.project A A v) = G v (A v) :=
  (T.fiber A S G v).tight (hu v)

theorem no_merge (ex : ∀ v, Exchange (S v) (G v))
    (hu : ∀ v, MaxWord (S v) (G v) (A v))
    (turns : ∀ i p q, T.C.left i = .inl p → T.C.right i = .inl q → Link S G A p q)
    (v : Fin n) {l r : Fin m}
    (path : TurnComponent (T.dom A S v) (T.score A S G v)
      (T.project A A v) l r) :
    TurnComponent (S v) (G v) (A v) l r := by
  refine ParitySites.no_merge (L := T.sites A v) (ex v) (hu v) ?_ path
  intro s hs
  obtain ⟨j,hl,hr,_⟩ := T.mem_sites A hs
  exact .rel _ _ (turns j _ _ hl hr).2

end
end TriangleFree.Search.Layout.Round

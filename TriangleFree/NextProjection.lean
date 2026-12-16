-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NextRow
public import TriangleFree.FirstProjection

@[expose] public section

/-!
Project the real visits of the next trace separately at each gate.
A visit to the center has no children at a real gate and contributes
no site. Its surviving marks retain their old coordinates.
-/

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual
open scoped Classical

noncomputable section

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D) (H : Table n m ℝ)
    (U : Assignment n m) (i : Fin B.k) {a : Port n m ⊕ Fin B.k}
    (c : ClosedCycle B.centerMate (B.edges H U i) (B.bits U i) a)

/-- Indices of visits with two real arguments at v. -/
abbrev AtNext (v : Fin n) :=
  {j : Fin c.k // ∃ z : Fin m × Fin m,
    c.C.left j = .inl (v,z.1) ∧ c.C.right j = .inl (v,z.2)}

def nextSite (v : Fin n) (j : B.AtNext H U i c v) : ParitySite m where
  i := j.property.choose.1
  j := j.property.choose.2
  distinct e := by
    obtain ⟨hl,hr⟩ := j.property.choose_spec
    exact c.C.separate j.val j.val (hl.trans
      ((congrArg (fun l => (Sum.inl (v,l) : Port n m ⊕ Fin B.k)) e).trans hr.symm))
  reference := xor (U v j.property.choose.1) (U v j.property.choose.2)

theorem next_coords (v : Fin n) (j : B.AtNext H U i c v) :
    c.C.left j.val = .inl (v,(B.nextSite H U i c v j).i) ∧
    c.C.right j.val = .inl (v,(B.nextSite H U i c v j).j) :=
  j.property.choose_spec

def nextSites (v : Fin n) : List (ParitySite m) :=
  (Finset.univ : Finset (B.AtNext H U i c v)).toList.map (B.nextSite H U i c v)

theorem mem_nextSites {v : Fin n} {s : ParitySite m} (hs : s ∈ B.nextSites H U i c v) :
    ∃ j, c.C.left j = .inl (v,s.i) ∧ c.C.right j = .inl (v,s.j) ∧
      s.reference = xor (U v s.i) (U v s.j) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl,hr⟩ := B.next_coords H U i c v j
  exact ⟨j.val,hl,hr,rfl⟩

theorem nextSites_pairwise (v : Fin n) :
    (B.nextSites H U i c v).Pairwise ParitySite.Apart := by
  unfold nextSites
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _))
  intro j t ne
  obtain ⟨jl,jr⟩ := B.next_coords H U i c v j
  obtain ⟨tl,tr⟩ := B.next_coords H U i c v t
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    exact ne (Subtype.ext (c.C.left_inj (by rw [jl,tl,eq])))
  · intro eq
    exact c.C.separate j.val t.val (by rw [jl,tr,eq])
  · intro eq
    exact c.C.separate t.val j.val (by rw [tl,jr,eq])
  · intro eq
    exact ne (Subtype.ext (c.C.right_inj (by rw [jr,tr,eq])))

def nextProj (v : Fin n) : Word m → Word m :=
  ParitySites.project (B.nextSites H U i c v)

def nextProject (Y : Assignment n m) : Assignment n m :=
  fun v => B.nextProj H U i c v (Y v)

theorem next_simultaneous (X : Word m) (j : Fin c.k) {v : Fin n} {l r : Fin m}
    (hl : c.C.left j = .inl (v,l)) (hr : c.C.right j = .inl (v,r)) :
    B.nextProj H U i c v X l = xor (xor (U v l) (U v r)) (xor (X l) (X r)) ∧
    B.nextProj H U i c v X r = false := by
  let t : B.AtNext H U i c v := ⟨j,(l,r),hl,hr⟩
  let s := B.nextSite H U i c v t
  have hs : s ∈ B.nextSites H U i c v := List.mem_map.mpr ⟨t,by simp,rfl⟩
  obtain ⟨a,b⟩ := B.next_coords H U i c v t
  have h₁ : s.i = l := congrArg Prod.snd (Sum.inl.inj (a.symm.trans hl))
  have h₂ : s.j = r := congrArg Prod.snd (Sum.inl.inj (b.symm.trans hr))
  rw [← h₁,← h₂]
  exact ParitySites.simultaneous (B.nextSites_pairwise H U i c v) X s hs

theorem next_project_pair (Y : Assignment n m) (j : Fin c.k) {p q : Port n m}
    (hl : c.C.left j = .inl p) (hr : c.C.right j = .inl q) :
    B.nextProject H U i c Y p.1 p.2 =
      xor (xor (U p.1 p.2) (U q.1 q.2)) (xor (Y p.1 p.2) (Y q.1 q.2)) ∧
    B.nextProject H U i c Y q.1 q.2 = false := by
  obtain ⟨v,l⟩ := p
  obtain ⟨w,r⟩ := q
  have turn := c.turns j
  rw [hl,hr] at turn
  have eq : v = w := (show Link B.dom H U (v,l) (w,r) from turn).1
  subst w
  exact B.next_simultaneous H U i c (Y v) j hl hr

theorem next_mark_zero (j : Fin c.k) {p q : Port n m}
    (hl : c.C.left j = .inl p) (hr : c.C.right j = .inl q) :
    B.nextProject H U i c U p.1 p.2 = false := by
  rw [(B.next_project_pair H U i c U j hl hr).1,Bool.xor_self]

theorem next_project_outside (Y : Assignment n m) (p : Port n m)
    (off : ∀ j, Sum.inl p ≠ c.C.left j ∧ Sum.inl p ≠ c.C.right j) :
    B.nextProject H U i c Y p.1 p.2 = Y p.1 p.2 := by
  apply ParitySites.outside
  intro s hs
  obtain ⟨j,hl,hr,_⟩ := B.mem_nextSites H U i c hs
  exact ⟨fun e => (off j).1 (by rw [hl,← e]),
    fun e => (off j).2 (by rw [hr,← e])⟩

def nextDom : Domain n m := fun v => (B.dom v).image (B.nextProj H U i c v)

def nextScore : Table n m ℝ :=
  fun v => ParitySites.score (B.nextSites H U i c v) (B.dom v) (H v)

theorem next_fiber (v : Fin n) :
    FiberMax (B.dom v) (H v) (B.nextProj H U i c v) (B.nextScore H U i c v) :=
  ParitySites.fiber _ _ _

theorem next_exchange (ex : ∀ v, Exchange (B.dom v) (H v)) (v : Fin n) :
    Exchange (B.nextDom H U i c v) (B.nextScore H U i c v) :=
  ParitySites.exchange _ (ex v)

theorem next_tight (hu : ∀ v, MaxWord (B.dom v) (H v) (U v)) (v : Fin n) :
    MaxWord (B.nextDom H U i c v) (B.nextScore H U i c v) (B.nextProject H U i c U v) ∧
    B.nextScore H U i c v (B.nextProject H U i c U v) = H v (U v) :=
  (B.next_fiber H U i c v).tight (hu v)

theorem next_no_merge (ex : ∀ v, Exchange (B.dom v) (H v))
    (hu : ∀ v, MaxWord (B.dom v) (H v) (U v)) (v : Fin n) {l r : Fin m}
    (path : TurnComponent (B.nextDom H U i c v) (B.nextScore H U i c v)
      (B.nextProject H U i c U v) l r) :
    TurnComponent (B.dom v) (H v) (U v) l r := by
  refine ParitySites.no_merge (L := B.nextSites H U i c v) (ex v) (hu v) ?_ path
  intro s hs
  obtain ⟨j,hl,hr,_⟩ := B.mem_nextSites H U i c hs
  have turn := c.turns j
  rw [hl,hr] at turn
  have linked : Link B.dom H U (v,s.i) (v,s.j) := turn
  exact .rel _ _ linked.2

end
end TriangleFree.Search.FirstCycle

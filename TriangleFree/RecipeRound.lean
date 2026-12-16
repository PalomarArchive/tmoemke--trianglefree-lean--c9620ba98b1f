-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePorts

@[expose] public section

/-!
Installing a trace on the original gate tests. A visit to an old
center removes exactly its two incident labels, and its remaining
labels cannot be consumed at any real site of the round.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {H : Family n m} {L : Layout (Port n m)}
    {f : MapAt n m} (T : L.Round k) (E : Frame W H L f) (b : Port n m ⊕ Port n m → Bool)

theorem inherited_iff {i : Fin k} {g : Finset (Port n m)} (visit : T.visit i = some g)
    {p q : Port n m} (hl : T.C.left i = .inr p) (hr : T.C.right i = .inr q)
    {u : Port n m} (hu : u ∈ g) : T.away u ↔ u ≠ p ∧ u ≠ q := by
  have hg := (T.center i g visit).1
  rw [T.away_clone ⟨g,hg,hu⟩]
  constructor
  · intro off
    simpa [hl,hr] using off i
  rintro ⟨lp,rq⟩ j
  cases h : T.visit j with
  | none =>
    obtain ⟨_,_,l,r⟩ := T.real j h
    simp [l,r]
  | some d =>
    by_cases same : g = d
    · subst d
      have eq := T.once i j g visit h
      subst j
      simp [hl,hr,lp,rq]
    obtain ⟨hd,a,ha,e,he,l,r⟩ := T.center j d h
    have away := Finset.disjoint_left.mp (L.apart _ hg _ hd same) hu
    rw [l,r]
    exact ⟨fun eq => away (Sum.inr.inj eq ▸ ha),fun eq => away (Sum.inr.inj eq ▸ he)⟩

theorem inherited_label {i : Fin k} {g : Finset (Port n m)} (visit : T.visit i = some g)
    {t : Test n m} (ht : t ∈ T.out E.lab b i) :
    ∃ p ∈ g, T.away p ∧ E.lab p = t := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
  rw [T.group_center visit,Finset.mem_filter] at hp
  exact ⟨p,hp.1,hp.2,(T.renew_away E.lab b hp.2).symm⟩

theorem inherited_out {i : Fin k} {g : Finset (Port n m)} (visit : T.visit i = some g)
    {p q : Port n m} (hp : p ∈ g) (hq : q ∈ g)
    (hl : T.C.left i = .inr p) (hr : T.C.right i = .inr q) :
    T.out E.lab b i = ((g.image E.lab).erase (E.lab p)).erase (E.lab q) := by
  have hg := (T.center i g visit).1
  ext t
  rw [Finset.mem_erase,Finset.mem_erase]
  constructor
  · intro ht
    obtain ⟨u,hu,away,rfl⟩ := T.inherited_label E b visit ht
    have ne := (T.inherited_iff visit hl hr hu).mp away
    have inj := E.inj u
    exact ⟨fun h => ne.2 (inj q (L.live_mark hg hu) (L.live_mark hg hq) h),
      fun h => ne.1 (inj p (L.live_mark hg hu) (L.live_mark hg hp) h),
      Finset.mem_image_of_mem _ hu⟩
  rintro ⟨nq,np,mem⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
  have away := (T.inherited_iff visit hl hr hu).mpr
    ⟨fun h => np (congrArg E.lab h),fun h => nq (congrArg E.lab h)⟩
  exact Finset.mem_image.mpr ⟨u,by rw [T.group_center visit]; exact Finset.mem_filter.mpr ⟨hu,away⟩,
    T.renew_away E.lab b away⟩

theorem recipe_center (across : T.Across b) (i : Fin k) (hi : ¬T.visit i = none) :
    Dual.Visit H (label E.lab (T.C.left i)) (label E.lab (T.C.right i))
      (ref b (T.C.left i) + ref b (T.C.right i)) (T.out E.lab b i) := by
  obtain ⟨g,h⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨mem,p,hp,q,hq,hl,hr⟩ := T.center i g h
  have ne := across i p q hl hr
  have one : ref b (.inr p) + ref b (.inr q) = 1 :=
    (by decide : ∀ a c : Bool, a ≠ c →
      (if a then (1 : ZMod 2) else 0) + (if c then 1 else 0) = 1) _ _ ne
  rw [T.inherited_out E b h hp hq hl hr,hl,hr,one]
  refine Dual.Visit.center _ (E.old _ mem) (Finset.mem_image_of_mem _ hp)
    (Finset.mem_image_of_mem _ hq) ?_
  intro eq
  have same := E.inj _ _ (L.live_mark mem hp) (L.live_mark mem hq) eq
  exact ne (by rw [same])

theorem recipe_survives (i : Fin k) (hi : ¬T.visit i = none) (t : Test n m)
    (ht : t ∈ T.out E.lab b i) : t ∈ E.A ∧
    ∀ j, T.visit j = none → t ≠ label E.lab (T.C.left j) ∧ t ≠ label E.lab (T.C.right j) := by
  obtain ⟨g,h⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨p,hp,off,rfl⟩ := T.inherited_label E b h ht
  have live := L.live_mark (T.center i g h).1 hp
  refine ⟨E.mem _ live,?_⟩
  intro j hj
  obtain ⟨u,v,hl,hr⟩ := T.real j hj
  rw [hl,hr]
  constructor
  · intro eq
    exact (off j).1 (by rw [hl,E.inj p u live (T.live_left hl) eq])
  intro eq
  exact (off j).2 (by rw [hr,E.inj p v live (T.live_right hr) eq])

theorem recipe_apart (i j : Fin k) (hi : ¬T.visit i = none) (hj : ¬T.visit j = none)
    (ne : i ≠ j) : Disjoint (T.out E.lab b i) (T.out E.lab b j) := by
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp hj
  refine Finset.disjoint_left.mpr ?_
  intro t ht ht'
  obtain ⟨p,hp,_,rfl⟩ := T.inherited_label E b hg ht
  obtain ⟨q,hq,_,eq⟩ := T.inherited_label E b hd ht'
  have mg := (T.center i g hg).1
  have md := (T.center j d hd).1
  have same := E.inj _ _ (L.live_mark md hq) (L.live_mark mg hp) eq
  have diff : g ≠ d := fun e => ne (T.once i j g hg (by rw [e,hd]))
  exact Finset.disjoint_left.mp (L.apart _ mg _ md diff) hp (same ▸ hq)

theorem recipe_separate (i j : Fin k) (hi : T.visit i = none) (hj : T.visit j = none)
    (ne : i ≠ j) :
    label E.lab (T.C.left i) ≠ label E.lab (T.C.left j) ∧
    label E.lab (T.C.left i) ≠ label E.lab (T.C.right j) ∧
    label E.lab (T.C.right i) ≠ label E.lab (T.C.right j) := by
  obtain ⟨p,q,l,r⟩ := T.real i hi
  obtain ⟨u,v,l',r'⟩ := T.real j hj
  rw [l,r,l',r']
  refine ⟨?_,?_,?_⟩
  · intro e
    exact ne (T.C.left_inj (by rw [l,l',E.inj _ _ (T.live_left l) (T.live_left l') e]))
  · intro e
    exact T.C.separate i j (by rw [l,r',E.inj _ _ (T.live_left l) (T.live_right r') e])
  intro e
  exact ne (T.C.right_inj (by rw [r,r',E.inj _ _ (T.live_right r) (T.live_right r') e]))

theorem recipe_wires (Y : Assignment n m) (agree : Agrees W Y) (z : Port n m ⊕ Port n m) :
    readTest Y (label E.lab z) = readTest Y (label E.lab (L.mate z)) := by
  rcases z with p | p <;> by_cases h : L.marked p
  · simp [label,mate,h]
  · simpa only [label,mate,ite_eq_right h,Sum.elim_inl] using E.paired Y agree p
  · simp [label,mate,h]
  · simp [label,mate,h]

/-- Every cycle with a single closing disagreement supplies an edit
on the original frontier, even with arbitrarily many absorbed centers. -/
theorem recipe (pos : 0 < k) (gate : T.AtGates) (across : T.Across b) (last : T.Last b) :
    Recipe W H E.A (fun i => label E.lab (T.C.left i)) (fun i => label E.lab (T.C.right i))
      (fun i => ref b (T.C.left i)) (fun i => ref b (T.C.right i))
      (CycleOdd.Trace.successor k) (fun i => T.visit i = none) (T.out E.lab b) := by
  refine ⟨E.hist,E.size,?_,T.recipe_separate E,T.recipe_center E b across,
    T.recipe_survives E b,T.recipe_apart E b,?_,?_⟩
  · intro i hi
    obtain ⟨p,q,hl,hr⟩ := T.real i hi
    have lp := T.live_left hl
    have lq := T.live_right hr
    refine ⟨hl.symm ▸ E.mem p lp,hr.symm ▸ E.mem q lq,?_,?_,?_⟩
    · rw [hl,hr]
      intro e
      exact T.C.separate i i (by rw [hl,hr,E.inj p q lp lq e])
    · rw [hl,hr]
      exact (E.gate p lp).trans ((gate i p q hl hr).trans (E.gate q lq).symm)
    · rw [out,T.group_real hl,Finset.image_singleton,T.renew_left E.lab b hl]
      rfl
  · intro Y agree i
    have wires := recipe_wires E Y agree (T.C.right i)
    rw [T.C.wire] at wires
    exact wires
  let j : Fin k := ⟨k-1,by omega⟩
  have final (i : Fin k) :
      b (T.C.right i) ≠ b (T.C.left (CycleOdd.Trace.successor k i)) ↔ i = j := by
    have h := last i
    rw [T.C.wire] at h
    change b (T.C.right i) ≠ b (T.C.left (CycleOdd.next i)) ↔ _
    rw [h,Fin.ext_iff]
    change i.val + 1 = k ↔ i.val = k - 1
    omega
  refine ⟨j,?_,?_⟩
  · exact (by decide : ∀ a c : Bool, a ≠ c →
      (if a then (1 : ZMod 2) else 0) ≠ (if c then 1 else 0)) _ _ ((final j).mpr rfl)
  intro i ne
  unfold ref
  rw [not_not.mp (mt (final i).mp ne)]

end TriangleFree.Search.Layout.Round

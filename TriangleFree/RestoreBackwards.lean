-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RestoreCycle

@[expose] public section

/-!
Genericity through one certified contraction, on integer variations.
The value group is arbitrary. In particular it need not be a discrete
group, and no independence of rational prices is assumed.

Use product words before the step, with one dummy bit per absorbed
center for the choice between its two cycle singletons. Retained
arguments include the real ends of all inherited marks. Changes of
the dummy bit are diagonal in reference coordinates. If the total
change on the surviving marks at an absorbed center is h, assign
an additional coefficient -h to its selected singleton. In reference
coordinates this contributes +h at that incidence.

The price used on a product word includes the adjustments frozen in
this step. On balanced variations this computes the original value,
since the adjustments are opposite on the ends of each wire. The
rational score in Cut may just code the equality classes of the actual
values on this finite set.
-/

namespace TriangleFree.Restore

variable {m n : ℕ} {K : Type*} [AddCommGroup K]

structure Contraction (m n : ℕ) (K : Type*) where
  cut : Cut m n
  price : Word m → K
  equal : ∀ X Y, cut.SameValue X Y → price X = price Y
  absorbed : Finset (Fin n)
  survivors : Fin n → Finset (Fin m)
  first : Word n
  dummy : ∀ X ∈ cut.words, ∀ i ∈ absorbed, cut.left X i = cut.right X i
  /-- The unchanged balance tests on the exterior. -/
  closed : Flow m → Prop
  origin : closed 0

namespace Contraction

variable (B : Contraction m n K)

def outside (X Y : Word m) := delta (B.cut.exterior X) (B.cut.exterior Y)

def inherited (X Y : Word m) (i : Fin n) : ℤ :=
  ∑ j ∈ B.survivors i, B.outside X Y j

def left (X Y : Word m) : Flow n := fun i =>
  delta (B.cut.left X) (B.cut.left Y) i +
    if i ∈ B.absorbed ∧ B.first i = true then B.inherited X Y i else 0

def right (X Y : Word m) : Flow n := fun i =>
  delta (B.cut.right X) (B.cut.right Y) i +
    if i ∈ B.absorbed ∧ B.first i = false then B.inherited X Y i else 0

/-- Count a fresh mark individually and the inherited marks of a
single absorbed center in aggregate. Individual inherited changes
are also retained in outside. -/
def marks (X Y : Word m) : Flow n := fun i =>
  if i ∈ B.absorbed then B.inherited X Y i
  else delta (B.cut.mark X) (B.cut.mark Y) i

/-- The generating pairs before contraction, balanced off the cycle
only when the external change passes the unchanged tests. -/
inductive Pre : Flow m → Flow n → Flow n → K → Prop
  | zero : Pre 0 0 0 0
  | pair (X Y : Word m) (hx : X ∈ B.cut.words) (hy : Y ∈ B.cut.words) :
      Pre (B.outside X Y) (B.left X Y) (B.right X Y) (B.price X - B.price Y)
  | add {A L R v A' L' R' v'} : Pre A L R v → Pre A' L' R' v' →
      Pre (A+A') (L+L') (R+R') (v+v')
  | scale {A L R v} (k : ℤ) : Pre A L R v → Pre (k • A) (k • L) (k • R) (k • v)

/-- It suffices to use generating pairs of lifts. We even allow
arbitrary lifts, charging their own prices. For actual projected
entries one uses maximizing lifts, so these prices are exact. -/
inductive Post : Flow m → Flow n → K → Prop
  | zero : Post 0 0 0
  | pair (X Y : Word m) (hx : X ∈ B.cut.words) (hy : Y ∈ B.cut.words) :
      Post (B.outside X Y) (B.marks X Y) (B.price X - B.price Y)
  | add {A M v A' M' v'} : Post A M v → Post A' M' v' → Post (A+A') (M+M') (v+v')
  | scale {A M v} (k : ℤ) : Post A M v → Post (k • A) (k • M) (k • v)

theorem embed {L R : Flow n} (var : B.cut.Variation L R) : B.Pre 0 L R 0 := by
  induction var with
  | zero => exact .zero
  | pair X Y same =>
    have ex : B.outside X Y = 0 := by
      funext i
      simp [outside,delta,same.2.2.1]
    have hl : B.left X Y = delta (B.cut.left X) (B.cut.left Y) := by
      funext i
      simp [left,inherited,ex]
    have hr : B.right X Y = delta (B.cut.right X) (B.cut.right Y) := by
      funext i
      simp [right,inherited,ex]
    have pair := Pre.pair (B := B) X Y same.1 same.2.1
    rwa [ex,hl,hr,B.equal X Y same,sub_self] at pair
  | add _ _ h h' => simpa using h.add h'
  | scale k _ h => simpa only [zsmul_zero] using h.scale k

omit [AddCommGroup K] in
theorem pair_even {X Y : Word m} (hx : X ∈ B.cut.words) (hy : Y ∈ B.cut.words)
    (i : Fin n) : Even (B.left X Y i - B.right X Y i - B.marks X Y i) := by
  by_cases ha : i ∈ B.absorbed
  · have eq : delta (B.cut.left X) (B.cut.left Y) i =
        delta (B.cut.right X) (B.cut.right Y) i := by
      simp [delta, B.dummy X hx i ha, B.dummy Y hy i ha]
    cases h : B.first i
    · exact ⟨-B.inherited X Y i, by simp [left,right,marks,ha,h,eq]; omega⟩
    · simp [left,right,marks,ha,h,eq]
  · cases a : B.cut.left X i <;> cases b : B.cut.left Y i <;>
      cases c : B.cut.right X i <;> cases d : B.cut.right Y i <;>
      simp [left,right,marks,ha,delta,Cut.mark,a,b,c,d]

theorem preliminary {A : Flow m} {M : Flow n} {v : K} (var : B.Post A M v) :
    ∃ L R, B.Pre A L R v ∧ ∀ i, Even (L i - R i - M i) := by
  induction var with
  | zero => exact ⟨0,0,.zero,by simp⟩
  | pair X Y hx hy => exact ⟨_,_,.pair X Y hx hy,B.pair_even hx hy⟩
  | add _ _ h h' =>
    obtain ⟨L,R,pre,e⟩ := h
    obtain ⟨L',R',pre',e'⟩ := h'
    refine ⟨_,_,pre.add pre',fun i => ?_⟩
    obtain ⟨p,hp⟩ := e i
    obtain ⟨q,hq⟩ := e' i
    exact ⟨p+q,by simp only [Pi.add_apply]; omega⟩
  | scale k _ h =>
    obtain ⟨L,R,pre,e⟩ := h
    refine ⟨_,_,pre.scale k,fun i => ?_⟩
    obtain ⟨p,hp⟩ := e i
    exact ⟨k*p,by simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,hp,mul_add]⟩

theorem even_defect {L R M : Flow n} (parity : ∀ i, Even (L i - R i - M i))
    (singleton : ∑ i, M i = 0) : Even (defect L R) := by
  choose f hf using parity
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hf i)
  rw [Finset.sum_sub_distrib,singleton,sub_zero,Finset.sum_add_distrib] at eq
  exact ⟨∑ i, f i,eq⟩

/-- A singleton center imposes total change zero. Under this single
equation every projected variation lifts with the same price and
unchanged exterior. Odd fresh changes are detected locally by the
parity conclusion even after all the corrections have been made. -/
theorem backwards (cert : B.cut.Certified) {A : Flow m} {M : Flow n} {v : K}
    (var : B.Post A M v) (singleton : ∑ i, M i = 0) :
    ∃ L R a, B.Pre A L R v ∧ Balanced L R a ∧ ∀ i, Even (L i - R i - M i) := by
  obtain ⟨L,R,pre,each⟩ := B.preliminary var
  obtain ⟨a,ha⟩ := even_defect each singleton
  obtain ⟨z,hz⟩ := (correct_iff L R a).mpr ha
  have corr := B.embed (B.cut.isolated cert z)
  refine ⟨_,_,a,?_,hz,?_⟩
  · simpa only [add_zero] using pre.add corr
  · intro i
    simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using each i

def GenericBefore : Prop :=
  ∀ A L R a, B.Pre A L R 0 → B.closed A → Balanced L R a →
    (∀ i, Even (A i)) ∧ Even a ∧ ∀ i, Even (L i) ∧ Even (R i)

def GenericAfter : Prop :=
  ∀ A M, B.Post A M 0 → B.closed A → ∑ i, M i = 0 →
    (∀ i, Even (A i)) ∧ ∀ i, Even (M i)

/-- The input genericity at a cut implies the local genericity
required for the singleton rigidity lemma. -/
theorem local_generic (gen : B.GenericBefore) : B.cut.Generic := by
  intro L R a var bal
  exact (gen 0 L R a (B.embed var) B.origin bal).2

theorem propagate (cert : B.cut.Certified) (gen : B.GenericBefore) :
    B.GenericAfter := by
  intro A M var closed total
  obtain ⟨L,R,a,pre,bal,each⟩ := B.backwards cert var total
  obtain ⟨retained,_,old⟩ := gen A L R a pre closed bal
  refine ⟨retained,fun i => ?_⟩
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := old i
  obtain ⟨r,hr⟩ := each i
  exact ⟨p-q-r,by omega⟩

end Contraction
end TriangleFree.Restore

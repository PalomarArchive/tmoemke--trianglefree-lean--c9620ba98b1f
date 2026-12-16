-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ParitySites
public import TriangleFree.DualRows

@[expose] public section

/-! Composition of finite gate tables. We pack the ports of n gates
of arity m into n*m coordinates. Fixed points of the wire involution are
free ports, including any padding. A two-cycle requires equal bits. -/
namespace TriangleFree.ParitySystem
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
open Dual
variable {n m : ℕ}

def read (X : Word (n*m)) : Assignment n m := fun v i => X (finProdFinEquiv (v,i))

def pack (A : Assignment n m) : Word (n*m) := fun k =>
  A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp] theorem read_pack (A : Assignment n m) : read (pack A) = A := by
  funext v i
  simp [read, pack]

@[simp] theorem pack_read (X : Word (n*m)) : pack (read (n := n) (m := m) X) = X := by
  funext k
  exact congrArg X ((finProdFinEquiv (m := n) (n := m)).apply_symm_apply k)

def product (S : Domain n m) : Finset (Word (n*m)) :=
  Finset.univ.filter fun X => ∀ v, read X v ∈ S v

@[simp] theorem mem_product (S : Domain n m) (X : Word (n*m)) :
    X ∈ product S ↔ ∀ v, read X v ∈ S v := by simp [product]

def weight (F : Table n m 𝕂) (X : Word (n*m)) : 𝕂 := ∑ v, F v (read X v)

variable {S : Domain n m} {F : Table n m 𝕂}

theorem flip_at (X : Word (n*m)) (v : Fin n) (i j : Fin m) :
    read (flip X (finProdFinEquiv (v,i)) (finProdFinEquiv (v,j))) v =
      flip (read X v) i j := by
  funext k
  simp [read, flip]

theorem flip_elsewhere (X : Word (n*m)) {v u : Fin n} (hu : u ≠ v) (i j : Fin m) :
    read (flip X (finProdFinEquiv (v,i)) (finProdFinEquiv (v,j))) u = read X u := by
  funext k
  simp [read, flip, hu]

theorem flip_mem {X : Word (n*m)} (hx : X ∈ product S)
    {v : Fin n} {i j : Fin m} (h : flip (read X v) i j ∈ S v) :
    flip X (finProdFinEquiv (v,i)) (finProdFinEquiv (v,j)) ∈ product S := by
  apply (mem_product _ _).mpr
  intro u
  by_cases hu : u = v
  · subst u
    rw [flip_at]
    exact h
  rw [flip_elsewhere _ hu]
  exact (mem_product _ _).mp hx u

/-- An exchange in one block leaves every other gate unchanged. -/
theorem exchange_product (h : ∀ v, Exchange (S v) (F v)) :
    Exchange (product S) (weight F) := by
  intro X hx Y hy a
  obtain ⟨⟨v,i⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective a
  intro ha
  obtain ⟨j,ne,hj,fx,fy,score⟩ := h v _ ((mem_product S X).mp hx v) _
    ((mem_product S Y).mp hy v) i ha
  refine ⟨finProdFinEquiv (v,j), by simpa using ne, hj,
    flip_mem hx fx, flip_mem hy fy, ?_⟩
  unfold weight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : u = v
  · subst u
    rw [flip_at, flip_at]
    exact score
  rw [flip_elsewhere _ hu, flip_elsewhere _ hu]

variable (W : Wires n m)

def mate (k : Fin (n*m)) : Fin (n*m) :=
  finProdFinEquiv (W.rev (finProdFinEquiv.symm k))

@[simp] theorem mate_mate (k : Fin (n*m)) : mate W (mate W k) = k := by
  unfold mate
  rw [Equiv.symm_apply_apply, W.inv, Equiv.apply_symm_apply]

/-- Orient each nontrivial wire from the smaller port index. -/
abbrev Starts := {k : Fin (n*m) // k < mate W k}

def site (a : Starts W) : ParitySite (n*m) :=
  ⟨a.val, mate W a.val, a.property.ne, false⟩

noncomputable def sites : List (ParitySite (n*m)) :=
  (Finset.univ : Finset (Starts W)).toList.map (site W)

theorem site_mem (a : Starts W) : site W a ∈ sites W :=
  List.mem_map.mpr ⟨a, by simp, rfl⟩

theorem pairwise : (sites W).Pairwise ParitySite.Apart := by
  unfold sites
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _))
  intro a b hab
  change a.val ≠ b.val ∧ a.val ≠ mate W b.val ∧ mate W a.val ≠ b.val ∧
    mate W a.val ≠ mate W b.val
  refine ⟨fun e => hab (Subtype.ext e), ?_, ?_, ?_⟩
  · intro e
    have ha := a.property
    rw [e, mate_mate] at ha
    exact ha.not_ge b.property.le
  · intro e
    have hb := b.property
    rw [← e, mate_mate] at hb
    exact hb.not_ge a.property.le
  · intro e
    have h := congrArg (mate W) e
    rw [mate_mate, mate_mate] at h
    exact hab (Subtype.ext h)

def free (X : Word (n*m)) : Word (n*m) := fun k => if mate W k = k then X k else false

def starts : Finset (Fin (n*m)) := Finset.univ.filter fun k => k < mate W k

def zeros : Word (n*m) := fun _ => false

theorem agrees_iff (X : Word (n*m)) :
    Agrees W (read X) ↔ ∀ k, X k = X (mate W k) := by
  constructor
  · intro h k
    have e := h (finProdFinEquiv.symm k)
    unfold read at e
    rw [Prod.mk.eta, Prod.mk.eta, Equiv.apply_symm_apply] at e
    exact e
  intro h p
  have e := h (finProdFinEquiv p)
  unfold mate at e
  rw [Equiv.symm_apply_apply] at e
  exact e

theorem agrees_starts (X : Word (n*m)) :
    Agrees W (read X) ↔ ∀ a : Starts W, X a.val = X (mate W a.val) := by
  rw [agrees_iff]
  refine ⟨fun h a => h a.val, ?_⟩
  intro h k
  rcases lt_trichotomy k (mate W k) with l | e | g
  · exact h ⟨k,l⟩
  · exact congrArg X e
  · have l : mate W k < mate W (mate W k) := by rw [mate_mate]; exact g
    have e := h ⟨mate W k,l⟩
    change X (mate W k) = X (mate W (mate W k)) at e
    rwa [mate_mate, eq_comm] at e

theorem start_value (X : Word (n*m)) (a : Starts W) :
    ParitySites.project (sites W) X a.val = xor (X a.val) (X (mate W a.val)) ∧
    ParitySites.project (sites W) X (mate W a.val) = false := by
  simpa only [site, Bool.false_xor] using
    ParitySites.simultaneous (pairwise W) X _ (site_mem W a)

theorem agrees_fixed (X : Word (n*m)) :
    Agrees W (read X) ↔ fixed (zeros (n := n) (m := m)) (starts W)
        (ParitySites.project (sites W) X) := by
  rw [agrees_starts]
  constructor
  · intro h k hk
    let a : Starts W := ⟨k,(Finset.mem_filter.mp hk).2⟩
    change false = ParitySites.project (sites W) X a.val
    rw [(start_value W X a).1, h a]
    simp
  intro h a
  have e := h a.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
  rw [(start_value W X a).1] at e
  change false = xor (X a.val) (X (mate W a.val)) at e
  cases h₁ : X a.val <;> cases h₂ : X (mate W a.val) <;> simp [h₁,h₂] at e ⊢

theorem project_free {X : Word (n*m)} (ha : Agrees W (read X)) :
    ParitySites.project (sites W) X = free W X := by
  funext k
  unfold free
  rcases lt_trichotomy k (mate W k) with l | e | g
  · rw [ite_eq_right l.ne.symm]
    exact ((agrees_fixed W X).mp ha k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)).symm
  · rw [ite_eq_left e.symm]
    apply ParitySites.outside
    intro s hs
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
    change k ≠ a.val ∧ k ≠ mate W a.val
    constructor
    · rintro rfl
      exact a.property.ne e
    · intro he
      rw [he, mate_mate] at e
      exact a.property.ne e.symm
  · rw [ite_eq_right g.ne]
    let a : Starts W := ⟨mate W k, by rw [mate_mate]; exact g⟩
    have h := (start_value W X a).2
    change ParitySites.project (sites W) X (mate W (mate W k)) = false at h
    rwa [mate_mate] at h

noncomputable def solutions (S : Domain n m) : Finset (Word (n*m)) := by
  classical
  exact (product S).filter fun X => Agrees W (read X)

@[simp] theorem mem_solutions (S : Domain n m) (X : Word (n*m)) :
    X ∈ solutions W S ↔ Feasible W S (read X) := by
  classical
  simp [solutions, Feasible]

noncomputable def boundaries (S : Domain n m) : Finset (Word (n*m)) :=
  (solutions W S).image (free W)

noncomputable def score (S : Domain n m) (F : Table n m 𝕂) : Word (n*m) → 𝕂 :=
  ParitySites.score (sites W) (product S) (weight F)

theorem boundaries_eq (S : Domain n m) :
    boundaries W S =
      ((product S).image (ParitySites.project (sites W))).filter
        (fixed (zeros (n := n) (m := m)) (starts W)) := by
  ext U
  constructor
  · intro hu
    obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hprod,ha⟩ := (mem_solutions W S X).mp hx
    rw [← project_free W ha]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ((mem_product S X).mpr hprod),
      (agrees_fixed W X).mp ha⟩
  intro hu
  obtain ⟨mem,fix⟩ := Finset.mem_filter.mp hu
  obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp mem
  have ha := (agrees_fixed W X).mpr fix
  exact Finset.mem_image.mpr ⟨X,(mem_solutions W S X).mpr ⟨(mem_product S X).mp hx,ha⟩,
    (project_free W ha).symm⟩

omit [IsStrictOrderedRing 𝕂] in
theorem fiber (S : Domain n m) (F : Table n m 𝕂) :
    FiberMax (solutions W S) (weight F) (free W) (score W S F) := by
  have hf := ParitySites.fiber (sites W) (product S) (weight F)
  constructor
  · intro X hx
    obtain ⟨hprod,ha⟩ := (mem_solutions W S X).mp hx
    rw [← project_free W ha]
    exact hf.bound X ((mem_product S X).mpr hprod)
  intro U hu
  change U ∈ boundaries W S at hu
  rw [boundaries_eq] at hu
  obtain ⟨mem,fix⟩ := Finset.mem_filter.mp hu
  obtain ⟨X,hx,rfl,eq⟩ := hf.attained U mem
  have ha := (agrees_fixed W X).mpr fix
  exact ⟨X,(mem_solutions W S X).mpr ⟨(mem_product S X).mp hx,ha⟩,
    (project_free W ha).symm, eq⟩

theorem exchange (h : ∀ v, Exchange (S v) (F v)) :
    Exchange (boundaries W S) (score W S F) := by
  rw [boundaries_eq]
  exact exchange_fixed (ParitySites.exchange _ (exchange_product h)) _ _

/-- On its free terminals a system of valuated gates is a valuation.
The score is the attained maximum over all compatible internal choices. -/
theorem valuation (h : ∀ v, Exchange (S v) (F v)) :
    EvenDomain (boundaries W S) ∧ Exchange (boundaries W S) (score W S F) ∧
      FiberMax (solutions W S) (weight F) (free W) (score W S F) :=
  ⟨even_of_exchange (exchange W h), exchange W h, fiber W S F⟩

omit [IsStrictOrderedRing 𝕂] in
theorem score_iff (S : Domain n m) (F : Table n m 𝕂) (U : Word (n*m)) (r : 𝕂) :
    U ∈ boundaries W S ∧ r ≤ score W S F U ↔
      ∃ A : Assignment n m, Feasible W S A ∧ free W (pack A) = U ∧
        r ≤ ∑ v, F v (A v) := by
  constructor
  · rintro ⟨hu, hr⟩
    obtain ⟨X, hx, rfl, eq⟩ := (fiber W S F).attained U hu
    exact ⟨read X, (mem_solutions W S X).mp hx, by rw [pack_read], hr.trans eq.ge⟩
  rintro ⟨A, ha, rfl, hr⟩
  have hx : pack A ∈ solutions W S := (mem_solutions W S _).mpr (by rwa [read_pack])
  refine ⟨Finset.mem_image_of_mem _ hx, le_trans ?_ ((fiber W S F).bound _ hx)⟩
  simpa only [weight,read_pack] using hr

end TriangleFree.ParitySystem

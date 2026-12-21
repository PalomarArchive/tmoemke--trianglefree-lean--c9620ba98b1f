-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexTable

@[expose] public section

/-! A query matrix that can be evaluated directly on explicit tables. Each
coordinate is obtained by comparing a bounded set with the column label.
The finite-type equivalences are used only for the correctness proof. -/
namespace TriangleFree
namespace Lift
variable {m d r d' r' : ℕ} {L : Lift m d r} {K : Lift m d' r'}

def Reindex (L : Lift m d r) (K : Lift m d' r') : Prop :=
  ∃ (ρ : Fin r ≃ Fin r') (σ : Fin d ≃ Fin d'),
    (∀ i, L.edgeRow i = K.edgeRow (ρ i)) ∧ ∀ i j, L.auxRow i j = K.auxRow (ρ i) (σ j)

theorem Reindex.projects (h : L.Reindex K) (y : Vec m) :
    L.Projects y ↔ K.Projects y := by
  obtain ⟨ρ,σ,e,a⟩ := h
  have rename (z : Vec d') : L.Holds y (z ∘ σ) ↔ K.Holds y z := by
    have row (i : Fin r) : dot (L.auxRow i) (z ∘ σ) = dot (K.auxRow (ρ i)) z :=
      Fintype.sum_equiv σ _ _ fun j => congrArg (· * z (σ j)) (a i j)
    simp only [Holds,e,row]
    exact ⟨fun h i => by simpa only [Equiv.apply_symm_apply] using h (ρ.symm i),
      fun h i => h (ρ i)⟩
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z ∘ σ.symm,(rename _).mp ?_⟩
    simpa [Function.comp_def] using hz
  · rintro ⟨z,hz⟩
    exact ⟨z ∘ σ,(rename _).mpr hz⟩

end Lift

namespace Query.Table
open Finset
variable {V A : Type} [DecidableEq V] [DecidableEq A] {m k : ℕ}

def columns (X : Table V) (Y : Table A) (k : ℕ) : Table (Cell V A k) :=
  (X.prod Y).sets k

def rows (X : Table V) (Y : Table A) (k m : ℕ) : Table (Row V A k m) :=
  let C := X.columns Y k
  C.plus (C.plus ((C.prod (X.prod flags)).plus ((fin m).prod flags)))

def cell (k : ℕ) (s : Finset (V × A)) : Cell V A k :=
  if h : s.card ≤ k then ⟨s,h⟩ else ⟨∅,by simp⟩

def point (C : Table (Cell V A k)) (s : Finset (V × A)) : Vec C.entries.length :=
  fun j => if cell k s = C.entries.get j then 1 else 0

def entriesAux (C : Table (Cell V A k)) (Y : Table A)
    (D : Spec V A m) (M : Word m) (accept : Finset (V × A) → Bool) :
    Row V A k m → Vec C.entries.length
  | .inl s => -C.point s.val
  | .inr (.inl s) => if accept s.val then 0 else C.point s.val
  | .inr (.inr (.inl (s,v,b))) =>
    if s.val.card < k then dir b •
      ((∑ a ∈ Y.asSet, C.point (insert (v,a) s.val)) - C.point s.val) else 0
  | .inr (.inr (.inr (i,b))) => -(dir b •
      (∑ a ∈ Y.asSet, (bit (D.pick i a) - bit (M i)) • C.point {(D.read i,a)}))

def matrix (X : Table V) (Y : Table A) (D : Spec V A m) (M : Word m) (k : ℕ)
    (accept : Finset (V × A) → Bool) :
    Lift m (X.columns Y k).entries.length (X.rows Y k m).entries.length where
  edgeRow := edge ∘ (X.rows Y k m).entries.get
  auxRow := (X.columns Y k).entriesAux Y D M accept ∘ (X.rows Y k m).entries.get

noncomputable def renumber {α : Type} [Fintype α] (X : Table α) :
    Fin X.entries.length ≃ Fin (Fintype.card α) :=
  X.equiv.trans (Fintype.equivFin α)

theorem renumber_get {α : Type} [Fintype α] (X : Table α) (i : Fin X.entries.length) :
    (Fintype.equivFin α).symm (X.renumber i) = X.entries.get i :=
  (Fintype.equivFin α).symm_apply_apply (X.equiv i)

variable [Fintype V] [Fintype A]

theorem point_eq (C : Table (Cell V A k)) (s : Finset (V × A)) (j : Fin C.entries.length) :
    C.point s j = δ (index k s) (C.renumber j) := by
  unfold point δ
  change _ = if Fintype.equivFin _ (cell k s) = _ then _ else _
  simp only [← Equiv.eq_symm_apply,renumber_get]

theorem entriesAux_eq (C : Table (Cell V A k)) (Y : Table A) (D : Spec V A m)
    (M : Word m) {accept : Finset (V × A) → Bool}
    (exactly : ∀ s, s.card ≤ k → (accept s = true ↔ D.legal s))
    (r : Row V A k m) (j : Fin C.entries.length) :
    C.entriesAux Y D M accept r j = aux D M k r (C.renumber j) := by
  classical
  rcases r with (s|s|⟨s,v,b⟩|⟨i,b⟩)
  · simp only [entriesAux,aux,Pi.neg_apply,point_eq]
  · simp only [entriesAux,aux,exactly s.val s.property]
    split
    · rfl
    · exact point_eq _ _ _
  · simp only [entriesAux,aux,marginal,asSet_eq]
    split
    · simp only [Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,point_eq]
    · rfl
  · simp only [entriesAux,aux,output,asSet_eq,Pi.neg_apply,Pi.smul_apply,Finset.sum_apply,point_eq]

theorem matrix_reindex (X : Table V) (Y : Table A) (D : Spec V A m) (M : Word m)
    {accept : Finset (V × A) → Bool}
    (exactly : ∀ s, s.card ≤ k → (accept s = true ↔ D.legal s)) :
    (X.matrix Y D M k accept).Reindex (D.matrix M k) := by
  refine ⟨(X.rows Y k m).renumber,(X.columns Y k).renumber,fun i => ?_,fun i j => ?_⟩
  · simp only [matrix,Spec.matrix,Function.comp_apply,renumber_get]
  · simp only [matrix,Spec.matrix,Function.comp_apply,renumber_get]
    exact entriesAux_eq _ _ _ _ exactly _ _

end Query.Table
end TriangleFree

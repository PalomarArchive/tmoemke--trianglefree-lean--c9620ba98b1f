-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkPage

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

abbrev AtSite (G : Graph n m) (e : Fin m) (v : Fin n) :=
  (G.edge e).1 = v ∨ (G.edge e).2 = v

def Opposite (M N : Word m) (i j : Fin m) :=
  M i ≠ N i ∧ M j = N i ∧ N j = M i

theorem Opposite.symm (h : Opposite M N i j) : Opposite M N j i :=
  ⟨by rw [h.2.1,h.2.2]; exact h.1.symm,h.2.2.symm,h.2.1.symm⟩

theorem Opposite.ne (h : Opposite M N i j) : i ≠ j := by
  rintro rfl
  exact h.1 h.2.1

/-- At a red edge use new assigned chords. At a blue edge use old
chords. The chosen charge need not be on a changing chord. -/
def Needs (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (e : Fin m) (K : G.Page) : Prop :=
  P.Sight T M N K ∧ e ∈ P.treeEdges T ∧ e ∈ K.val ∧
  ((M e = true ∧ N e = false ∧ N (P.chordOf T K) = true ∧ pay K = e) ∨
   (M e = false ∧ N e = true ∧ M (P.chordOf T K) = true))

def Busy (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (e : Fin m) : Prop :=
  ∃ K, P.Needs T M N pay e K

/-- One changing chord is enough. Give it priority even if some
other available chord is common to both words. -/
def Wants (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (e : Fin m) (K : G.Page) : Prop :=
  P.Needs T M N pay e K ∧ M (P.chordOf T K) ≠ N (P.chordOf T K)

theorem Wants.opp (h : P.Wants T M N pay e K) : Opposite M N e (P.chordOf T K) := by
  rcases h with ⟨⟨_,_,_,⟨a,b,c,_⟩|⟨a,b,c⟩⟩,ne⟩
  · rw [c] at ne
    simp [Opposite,a,b,c,Bool.eq_false_iff.mpr ne]
  rw [c] at ne
  simp [Opposite,a,b,c,Bool.eq_false_iff.mpr ne.symm]

noncomputable def target (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (e : Fin m) : Option G.Page :=
  if h : ∃ K, P.Wants T M N pay e K then some h.choose else none

theorem target_wants (h : P.target T M N pay e = some K) : P.Wants T M N pay e K := by
  unfold target at h
  split at h
  next ex =>
    obtain rfl := Option.some.inj h
    exact ex.choose_spec
  contradiction

theorem Wants.chosen (h : P.Wants T M N pay e K) :
    ∃ L, P.target T M N pay e = some L := by
  have ex : ∃ L, P.Wants T M N pay e L := ⟨K,h⟩
  exact ⟨ex.choose,dite_eq_left ex⟩

end TriangleFree.Forest.Model

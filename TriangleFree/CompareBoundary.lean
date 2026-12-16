-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareTable
public import TriangleFree.CompareSites
public import TriangleFree.CompareCounts

@[expose] public section

namespace TriangleFree.Forest.Tag
open Finset
variable {n : ℕ}

theorem match_labels {u v : Fin n} {h : u ≠ v} (A B : Word (n+n))
    (hu : Even (units (Fin.append id id) A u + units (Fin.append id id) B u))
    (hv : Even (units (Fin.append id id) A v + units (Fin.append id id) B v))
    (same : ∀ i, i ≠ u → i ≠ v →
      units (Fin.append id id) A i = units (Fin.append id id) B i) :
    ∃ Z, units (Fin.append id id) A = units (Fin.append id id) Z ∧
      ParitySites.project (bookProject u v h) Z = ParitySites.project (bookProject u v h) B := by
  let Z : Word (n+n) := Fin.append
    (fun i => if i = u ∨ i = v then A (Fin.castAdd n i) else B (Fin.castAdd n i))
    (fun i => if i = u ∨ i = v then A (Fin.natAdd n i) else B (Fin.natAdd n i))
  have eq : units (Fin.append id id) A = units (Fin.append id id) Z := by
    funext i
    by_cases hit : i = u ∨ i = v
    · simp only [units_pair,Z,Fin.append_left,Fin.append_right,hit,↓reduceIte]
    rw [same i (fun eq => hit (.inl eq)) (fun eq => hit (.inr eq))]
    simp only [units_pair,Z,Fin.append_left,Fin.append_right,hit,↓reduceIte]
  refine ⟨Z,eq,book_eq.mpr ⟨by rwa [← eq],by rwa [← eq],?_⟩⟩
  intro i iu iv
  simp only [Z,Fin.append_left,Fin.append_right,iu,iv,or_self,↓reduceIte,and_self]

end TriangleFree.Forest.Tag

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

noncomputable def projectAt (G : Graph n m) (e : Fin m) :=
  Tag.bookProject (G.edge e).1 (G.edge e).2 (G.ordered e).ne

def Labels (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (X : Word m)
    (B : Word (n+n)) : Prop :=
  let U := P.fan T X e (G.edge e).1
  let V := P.fan T X e (G.edge e).2
  let C := (P.routed T X e).card
  let c := Tag.units (Fin.append id id) B
  Even (c (G.edge e).1 + U.card + (X e).toNat + C) ∧
  Even (c (G.edge e).2 + V.card + (X e).toNat + C) ∧
  ∀ i, i ≠ (G.edge e).1 → i ≠ (G.edge e).2 → c i = tips e i U V

theorem HubPlan.boundary_iff (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) {B : Word (n+n)} (labels : P.Labels T e X B) (Z : Pick G) :
    P.Boundary T e (projectAt G e) Z (ParitySites.project (projectAt G e) B) ↔
      P.BookFits T X e Z.1 Z.2.1 Z.2.2 := by
  obtain ⟨bu,bv,bi⟩ := labels
  constructor
  · rintro ⟨ok,A,cnt,eq⟩
    obtain ⟨au,av,ai⟩ := Tag.book_eq.mp eq
    rw [R.pick_fits_iff l ev he X Z ok,cnt]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.even_iff] at bu au ⊢
      omega
    · rw [Nat.even_iff] at bv av ⊢
      omega
    intro i iu iv
    rw [← bi i iu iv,Tag.units_pair,Tag.units_pair,(ai i iu iv).1,(ai i iu iv).2]
  intro fit
  have ok : P.PickOK T e Z := by
    refine ⟨?_,fit.left,fit.right⟩
    intro K hk
    rw [fit.union] at hk
    exact fan_frame (G.links_edge e) hk
  obtain ⟨A,cnt⟩ := Tag.two_positions _ (R.pick_cap l ev he Z ok)
  obtain ⟨au,av,ai⟩ := (R.pick_fits_iff l ev he X Z ok).mp fit
  rw [cnt] at au av ai
  refine ⟨ok,?_⟩
  rw [cnt]
  refine Tag.match_labels A B ?_ ?_ (fun i iu iv => (ai i iu iv).trans (bi i iu iv).symm)
  · rw [Nat.even_iff] at bu au ⊢
    omega
  · rw [Nat.even_iff] at bv av ⊢
    omega

end TriangleFree.Forest.Model

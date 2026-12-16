-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Restore
public import TriangleFree.RestoreExposure
public import TriangleFree.TurnsFlex

@[expose] public section

/-!
Interface between the price path and the two inductions. A local
description at an accessible exterior gives the projected exchange
table of all roots and, at each zero root, a table with its two
children exposed. These descriptions need only be supplied before
a local operation, not at every intermediate point of the motion.
-/

namespace TriangleFree.Restore.Forest

open TriangleFree.Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m n : ℕ} (F : Forest m n)

/-- At a zero root we specify the table before the last parity fee.
The two reference maximizers may have different exterior words.
The lift condition applies only after the exterior has been fixed. -/
structure Children (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    (D : Finset (Fin n)) (X : Word m) (p : Fin n) where
  d : ℕ
  S : Finset (Word d)
  score : Word d → 𝕂
  i : Fin d
  j : Fin d
  test : Fin 1 → Finset (Fin d)
  offset : Word 1
  fee : Prices 𝕂 1
  current : Word d
  pair : test 0 = {i,j}
  pos : 0 < fee 0
  exchange : Exchange S score
  bit : current i = F.orientation X p
  best : MaxWord S (withFees score test offset fee) current
  off : siteBit test offset current 0 = 0
  refs : ∀ b : Bool, ∃ Y, MaxWord S (withFees score test offset fee) Y ∧
    Y i = b ∧ siteBit test offset Y 0 = 0
  lift : ∀ Y, MaxWord S (withFees score test offset fee) Y →
    siteBit test offset Y 0 = 0 → (∀ k, k ≠ i → k ≠ j → Y k = current k) →
    ∃ Z ∈ F.words, F.Same D X Z ∧ F.orientation Z p = Y i

theorem reverse_root {D : Finset (Fin n)} {X : Word m} {p : Fin n}
    (c : F.Children 𝕂 D X p) :
    ∃ Z ∈ F.words, F.Same D X Z ∧ F.orientation X p ≠ F.orientation Z p := by
  have pair (t : Fin 1) : c.i ∈ c.test t ∧ c.j ∈ c.test t := by
    have e : t = 0 := Subsingleton.elim _ _
    simp [e,c.pair]
  have turn := path_flexibility c.exchange c.pair pair
    (fun t => (Subsingleton.elim t 0 : t = 0).symm ▸ c.pos.le) c.pos
    (fun b => by
      obtain ⟨Y,hy,hi,off⟩ := c.refs b
      exact ⟨Y,hy,hi,fun t _ => by rwa [Subsingleton.elim t 0]⟩) c.best c.off
  have off : siteBit c.test c.offset (flip c.current c.i c.j) 0 = 0 :=
    (siteBit_keep _ _ turn.1 (iff_of_true (pair 0).1 (pair 0).2)).trans c.off
  obtain ⟨Z,hz,stay,opp⟩ := c.lift _ turn.2 off (fun k a b => by simp [flip,a,b])
  exact ⟨Z,hz,stay,by simp [opp,flip,c.bit]⟩

/-- Deleting all roots of vanishing fee exposes exactly these sites. -/
def batch {d : ℕ} (D : Finset (Fin n)) (r : Roots d)
    (label : Fin d → Fin n) (b : Prices 𝕂 d) : Finset (Fin n) :=
  D ∪ (r.roots.filter (fun i => b i = 0)).image label

omit [IsStrictOrderedRing 𝕂] in
theorem mem_batch {d : ℕ} {D : Finset (Fin n)} {r : Roots d}
    {label : Fin d → Fin n} {b : Prices 𝕂 d} {p : Fin n} :
    p ∈ batch D r label b ↔ p ∈ D ∨ ∃ i ∈ r.roots, b i = 0 ∧ label i = p := by
  simp [batch,and_assoc]

/-- The deletion hypothesis concerns only closure of the auxiliary
state representation under price motion and discarding zero terms.
It gives no alternative orientation and imposes no order on removals. -/
structure LocalData (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    (D : Finset (Fin n)) (X : Word m) where
  d : ℕ
  r : Roots d
  label : Fin d → Fin n
  fresh : ∀ i ∈ r.roots, label i ∉ D
  output : ∀ i ∈ r.roots, F.mark X (label i) = r.X i
  score : Word d → 𝕂
  fees : Prices 𝕂 d
  start : r.Good score
  pos : r.Positive fees
  table : ∀ i ∈ r.roots, r.X i = false → F.Children 𝕂 D X (label i)
  delete : ∀ G b, r.Route score fees G b → r.EndPoint G b →
    ∀ Z ∈ F.words, F.Same D X Z → F.witness (batch D r label b) Z

def LocalTables (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] : Prop :=
  ∀ D X, F.Ready D X → (∃ i : Fin n, i ∉ D) → Nonempty (F.LocalData 𝕂 D X)

theorem local_exposure (tables : F.LocalTables 𝕂) : F.Exposure := by
  intro D X hx someSite
  obtain ⟨c⟩ := tables D X hx someSite
  obtain ⟨G,b,path,done⟩ := c.r.expose c.start c.pos
  let E := batch D c.r c.label b
  have ready (Z) (hz : Z ∈ F.words) (same : F.Same D X Z) : F.Ready E Z :=
    ⟨hz,Z,c.delete G b path done Z hz same,fun _ _ => rfl⟩
  have sub : D ⊂ E := by
    obtain ⟨i,hi,off⟩ := done.2.2.1
    exact ⟨fun _ h => mem_batch.mpr (.inl h),fun rev =>
      c.fresh i hi (rev (mem_batch.mpr (.inr ⟨i,hi,off,rfl⟩)))⟩
  have only (p) (hp : p ∈ E) (hd : p ∉ D) (zero : F.mark X p = false) :
      c.label c.r.u = p := by
    obtain ⟨i,hi,van,eq⟩ := (mem_batch.mp hp).resolve_left hd
    have off : c.r.X i = false := by rw [← c.output _ hi,eq,zero]
    exact (congrArg c.label (done.2.2.2 _ hi van off).symm).trans eq
  refine ⟨E,sub,ready X hx.1 (fun _ _ => rfl),?_⟩
  intro p hp hd zero
  have eq := only p hp hd zero
  refine ⟨fun j hj h' z => (only j hj h' z).symm.trans eq,?_⟩
  have off : c.r.X c.r.u = false := by rw [← c.output _ c.r.root,eq,zero]
  obtain ⟨Z,hz,stay,opp⟩ := F.reverse_root (c.table _ c.r.root off)
  exact ⟨Z,ready Z hz stay,stay,by rwa [← eq]⟩

theorem restore_from_tables (inc : F.Incidence) (P : ∀ i, F.Projection i)
    (tables : F.LocalTables 𝕂) {X : Word m} (start : F.Ready ∅ X)
    {target : Fin n → Bool × Bool} (plan : F.Plan target) :
    ∃ Z ∈ F.words, F.view Z = target :=
  F.restore inc P (F.local_exposure tables) start plan

end TriangleFree.Restore.Forest

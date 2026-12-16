-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InnerRigid

@[expose] public section

/-! Read the transcript by a scan of its entries. In particular neither
query detection nor reading a bit enumerates the alphabet of possible answers. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} (G : Graph n m) (s : Finset (Fin n × Star m))

def queries : Finset (Fin n) := s.image Prod.fst

theorem mem_queries (v : Fin n) : v ∈ queries s ↔ innerQuery s v := by
  simp [queries, innerQuery]

def said : Finset (Fin m) := s.biUnion fun p => p.2.1.val

def scanN : Word m := fun e => decide (e ∈ said s)

theorem scanN_eq : scanN s = reported s := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [reported_iff]
  rw [scanN, decide_eq_true_eq, said, mem_biUnion]
  constructor
  · rintro ⟨⟨v,a⟩,ha,h⟩
    exact ⟨v,a,ha,h⟩
  · rintro ⟨v,a,ha,h⟩
    exact ⟨(v,a),ha,h⟩

def scanM (M : Word m) : Word m := fun e =>
  if (G.edge e).1 ∈ queries s ∨ (G.edge e).2 ∈ queries s then M e else false

theorem scanM_eq (M : Word m) : G.scanM s M = G.innerView s M := by
  funext e
  classical
  unfold scanM innerView
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  simp only [innerTouch, mem_queries]

/-- Quantify over the supplied data even when a full `Fintype` instance exists. -/
def scanAll {α : Type} (t : Finset α) (f : α → Bool) : Bool :=
  decide (∀ a ∈ t, f a = true)

@[simp] theorem scanAll_iff {α : Type} (t : Finset α) (f : α → Bool) :
    scanAll t f = true ↔ ∀ a ∈ t, f a = true := by
  rw [scanAll, decide_eq_true_eq]


def checkCoherent : Bool :=
  letI : DecidableEq (Fin 8 → Fin 3) := fun _ _ => inferInstance
  scanAll s fun p => scanAll s fun q => decide (p.1 = q.1 → p.2 = q.2)

theorem checkCoherent_iff : checkCoherent s = true ↔ Query.Coherent s := by
  simp only [checkCoherent, scanAll_iff, decide_eq_true_eq]
  constructor
  · intro h v a b ha hb
    exact h (v,a) ha (v,b) hb rfl
  · rintro h ⟨v,a⟩ ha ⟨w,b⟩ hb (e : v = w)
    subst w
    exact h v a b ha hb

end TriangleFree.Graph

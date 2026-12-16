-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainTrackLabels
public import TriangleFree.TurnTrackPortsBase

@[expose] public section

namespace TriangleFree.Wiring.Track.PageData
open Finset TriangleGate TurnPath
variable {n m r : ℕ} {G : Graph n m} {K : G.Page}
    {D : Track 3 m r} {M N : Word m} {W : Word 6}

theorem load (data : D.PageData K M N) (P : D.Places (pageSplit W))
    (hk : 0 < m) (labels : D.Labels (pageSplit W)) (J : Finset (Fin m)) (i : Fin n) :
    let Z := fun j => (P (pagePair j).1).nextWord (pagePair j).2
    let s := tag D.step ∘ (fun j => D.owner P hk (pagePair j).1 (pagePair j).2)
    (∑ j, if (triOrder K).u (vertex j) = i then bit (blend W Z s J j) else 0) =
      ∑ e ∈ K.val, G.incidence i e * bit (blend M N (tag D.step) J e) := by
  intro Z s
  apply (triOrder K).physical_of_split
  intro v
  have eq : pageSplit (blend W Z s J) v =
      blend (pageSplit W v) (P v).nextWord (tag D.step ∘ D.owner P hk v) J := by
    funext j
    have place (a : Fin 3 × Fin 2) : Z (pagePair.symm a) = (P a.1).nextWord a.2 := by
      unfold Z
      rw [pagePair.apply_symm_apply]
    simp [place,s,pageSplit,blend]
  rw [eq,D.hybrid_load P hk labels,data.edges]
  refine sum_congr rfl fun e he => ?_
  rw [data.left v e he,data.right v e he,Graph.incidence,blend]
  split_ifs <;> simp [bit]

end TriangleFree.Wiring.Track.PageData

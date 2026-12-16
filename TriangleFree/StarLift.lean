-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.QueryPoint
public import TriangleFree.DoubleLift
public import TriangleFree.DoubleEncode
public import TriangleFree.DoubleStarSize
public import TriangleFree.DoubleRigid

@[expose] public section

/-! Explicit dimensions and the extension proof for a tagged star lift.
A question at an original vertex reads both copies and the two slack bits.
Only the tags, never the projected edge values, may depend on the tests. -/
namespace TriangleFree.Graph
open Query DoubleWord
open scoped Classical

abbrev StarTest (n m : ℕ) := Finset (Fin n × Star m) → Prop
noncomputable abbrev starDim (n m k : ℕ) := dim (Fin n) (Star m) k
noncomputable abbrev starRows (n m k : ℕ) := count (Fin n) (Star m) k m

theorem star_dim_bound (n m k : ℕ) : starDim n m k ≤ (n * ((m+1)^4 * 4 * 3^8) + 1)^k := by
  refine (small_card_le (Fin n × Star m) k).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left n (star_card_le m)) _) _

theorem star_rows_eq (n m k : ℕ) :
    starRows n m k = (2 + 2 * n) * starDim n m k + 2 * m := by
  simp only [starRows,count,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,starDim,dim]
  ring

variable {n m k : ℕ} (G : Graph n m) {M : Word m} {test : StarTest n m}

noncomputable def starLift (M : Word m) (k : ℕ) (test : StarTest n m) :
    Lift m (starDim n m k) (starRows n m k) := (G.starSpec test).matrix M k

def Labels (M : Word m) (k : ℕ) (test : StarTest n m) : Prop :=
  ∀ (B : DoubleWord n m) (hb : G.DoubleFeasible B), first B ≠ M →
    Indecomposable G.doubleFamily (G.double M) B →
    ∃ tags, ∀ s, s.card ≤ k → Reports (G.encodeStar hb tags) s → test s

theorem star_extends (hm : G.Feasible M) (hk : 0 < k) (labels : G.Labels M k test) :
    (G.starLift M k test).Extends G.family M := by
  refine G.extends_of_double hm fun B hB ne hi => ?_
  have hb := (G.mem_doubleFamily _).mp hB
  obtain ⟨tags,legal⟩ := labels B hb ne hi
  exact point (D := G.starSpec test) hk (G.encodeStar hb tags)
    (fun s hs r => ⟨G.encode_ok hb tags r,legal s hs r⟩) (G.encode_pick hb tags test)

theorem star_forward (hm : G.Feasible M) (hk : 0 < k) (labels : G.Labels M k test)
    {y : Vec m} (hy : InCone G.family M y) : G.cone M (G.starLift M k test) y :=
  G.cone_forward (G.star_extends hm hk labels) _ hy

theorem star_normalized (hk : 0 < k) {y : Vec m} (hy : G.cone M (G.starLift M k test) y) :
    y = 0 ∨ ∃ (t : ℚ) (P : Law (Fin n) (Star m) k), 0 < t ∧ Sound (G.starSpec test) P ∧
        y = t • gain (G.starSpec test) M P.mass :=
  normalized hk hy.2

theorem bare_labels (M : Word m) (k : ℕ) : G.Labels M k (fun _ => True) :=
  fun _ _ _ _ => ⟨fun _ _ => 0, fun _ _ _ => trivial⟩

end TriangleFree.Graph

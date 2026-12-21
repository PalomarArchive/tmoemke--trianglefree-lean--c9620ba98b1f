-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.RatSpec
public import BitMatch.Queries
public import BitMatch.SearchBounds

@[expose] public section

namespace BitMatch.Caller
open TriangleFree TriangleFree.Lp RationalLP
variable {n m d p r : ℕ}

theorem pack_eqRows (a : Vec p) (b : ℚ) :
    packRows (equality a b) = eqRows (List.ofFn a) b := by
  rw [equality,pack_append,pack_one,pack_one,eqRows,List.map_ofFn]
  rfl

theorem negUnit_eq (i : Fin m) : negUnit m i.val = List.ofFn (Graph.lower i) := by
  apply Codec.tabulate
  intro j
  simp [Graph.lower, Fin.val_inj]

theorem pad_eq (a : Vec m) (d : ℕ) :
    pad (List.ofFn a) d = List.ofFn (Fin.append a (0 : Vec d)) := by
  rw [List.ofFn_fin_append,pad]
  exact congrArg (List.ofFn a ++ ·) (List.ofFn_const d (0 : ℚ)).symm

def canon (G : Graph n m) (M : Word m) (L : Lift m d r) (w : Vec m) : Plan :=
  (List.ofFn w, d, packRows (G.normalRows M L))

variable (G : Graph n m) (M : Word m) (L : Lift m d r) (w : Vec m)

theorem obj_eq : obj (canon G M L w) = List.ofFn (Fin.append w (0 : Vec d)) :=
  pad_eq w d

theorem threshold_spec (t : ℚ) :
    threshold (canon G M L w) t = true ↔
      ∃ Y, t ≤ dot (G.normalLP M L w).obj Y ∧ (G.normalLP M L w).Holds Y := by
  let a := Fin.append w (0 : Vec d)
  let R : Rows (m+d) 1 := fun _ => (-a,-t)
  have he : packRows R = [((List.ofFn a).map Neg.neg,-t)] := by
    rw [List.map_ofFn]; exact pack_one (-a) (-t)
  have hh (Y : Vec (m+d)) : Satisfies R Y ↔ t ≤ dot a Y := by
    simp [Satisfies, R]
  rw [threshold,obj_eq,List.length_ofFn]
  change qfeas (m+d, ((List.ofFn a).map Neg.neg,-t) :: packRows (G.normalRows M L)) = true ↔ _
  rw [← List.singleton_append, ← he, ← pack_append,pack_spec]
  simp only [satisfies_append,hh]
  rfl

theorem optimum_spec {S : Finset (Word m)} (hK : Exact S M (G.cone M L))
    (ans : Reply m) (h : Correct M (G.cone M L) w ans) :
    optimum (canon G M L w) = match ans with
      | none => 0
      | some (v,_) => max 0 v := by
  rcases ans with _ | ⟨v,ask⟩
  · refine gridRecover_spec _ _ 0 ⟨0, by simp, Nat.zero_le _⟩ ?_
    intro t ht
    rw [threshold_spec]
    exact ⟨fun ⟨y,_,hy⟩ => (h ((G.normal_feasible M L w).mp ⟨y,hy⟩)).elim,
      fun h => (ht.not_ge h).elim⟩
  obtain ⟨hb,y,hy,hyv⟩ := (G.normal_answers M L w v).mpr ⟨h.1,h.2.1⟩
  refine gridRecover_spec _ _ _ (grid_bound hK h) ?_
  intro t ht
  rw [threshold_spec, le_max_iff, or_iff_right ht.not_ge]
  exact ⟨fun ⟨Y,ht,hY⟩ => ht.trans (hb Y hY),fun ht => ⟨y,ht.trans hyv.ge,hy⟩⟩

def mask (m : ℕ) (Z : List ℕ) : Finset (Fin m) := Finset.univ.filter fun i => i.val ∈ Z

@[simp] theorem mem_mask (i : Fin m) (Z : List ℕ) : i ∈ mask m Z ↔ i.val ∈ Z := by
  simp [mask]

theorem fixVec_eq (Z : List ℕ) (i : Fin m) :
    fixVec (canon G M L w) Z i.val = List.ofFn (Graph.zeroRow d (mask m Z) i) := by
  simp only [fixVec, canon, List.length_ofFn, decide_eq_true_eq, negUnit_eq,
    Graph.zeroRow,mem_mask]
  split
  · exact pad_eq _ _
  · rw [← pad_eq]
    change _ = pad (List.ofFn (fun _ : Fin m => (0:ℚ))) _
    rw [List.ofFn_const]

theorem fixRows_eq (Z : List ℕ) :
    fixRows (canon G M L w) Z = packRows (zeros (Graph.zeroRow d (mask m Z))) := by
  have he : (List.range (canon G M L w).1.length).map (fixVec (canon G M L w) Z) =
      List.ofFn (fun i => List.ofFn (Graph.zeroRow d (mask m Z) i)) := by
    change (List.range (List.ofFn w).length).map _ = _
    rw [List.length_ofFn]
    exact Codec.tabulate (fixVec_eq G M L w Z)
  simp only [fixRows,he,nullRows,List.map_ofFn,pack_zeros,Function.comp_def]
  rfl

theorem trial_spec (v : ℚ) (Z : List ℕ) :
    trial (canon G M L w) v Z = true ↔ ZeroFeasible M (G.cone M L) w v (mask m Z) := by
  rw [trial,obj_eq,List.length_ofFn,fixRows_eq,← pack_eqRows,← pack_append,
    ← G.face_feasible M L w v]
  let R := Fin.append (equality (Fin.append w (0 : Vec d)) v)
    (zeros (Graph.zeroRow d (mask m Z)))
  change qfeas (m+d,packRows (G.normalRows M L) ++ packRows R) = true ↔ _
  rw [← pack_append,pack_spec]
  rfl
end BitMatch.Caller

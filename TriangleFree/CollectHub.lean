-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectSite
public import TriangleFree.Exchange
public import TriangleFree.OccupyProduct

@[expose] public section

/-! Replace the degree at one hub by any load in {0,1,2} of the
same parity. A pair of equal fresh bits supplies both possibilities
at even parity. Project one of these bits together with the old hub
coordinates. The other bit is still available at the same hub. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ} {α : Type} {D : α → Prop} {cnt : α → Fin n → ℕ} {val : α → ℚ}

def twins : Finset (Word 2) := (univ : Finset Bool).image (fun t _ => t)

theorem exchange_twins : Exchange twins (fun _ => (0 : ℚ)) := by
  intro X hx Y hy i hi
  apply Exposure.exchange_two hx hy hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  change u ≠ v at hi
  simp [dist,hi]

theorem twin_read (c : ℕ) (u : Fin 3) (even : Even (c + u.val)) :
    ∃ t : Bool, (c + t.toNat) % 2 + t.toNat = u.val := by
  rw [Nat.even_iff] at even
  by_cases two : u.val = 2
  · exact ⟨true,by simp only [Bool.toNat_true]; omega⟩
  exact ⟨false,by simp only [Bool.toNat_false]; omega⟩

theorem twin_write (c : ℕ) (t : Bool) :
    ∃ u : Fin 3, Even (c + u.val) ∧ (c + t.toNat) % 2 + t.toNat = u.val := by
  have bound : t.toNat ≤ 1 := by cases t <;> decide
  refine ⟨⟨(c + t.toNat) % 2 + t.toNat,by omega⟩,?_,rfl⟩
  rw [Nat.even_iff]
  dsimp only
  omega

theorem TableRep.hub (r : TableRep D cnt val l) (v : Fin n) :
    Nonempty (TableRep (fun a : α × Fin 3 => D a.1 ∧ Even (cnt a.1 v + a.2.val))
      (fun a => Function.update (cnt a.1) v a.2.val) (fun a => val a.1) (l+2)) := by
  classical
  obtain ⟨L,site⟩ := collapse r.loc v
  let loc : Fin (l+2) → Fin n := Fin.append r.loc (fun _ : Fin 2 => v)
  let S := product r.S twins
  let F := sumScore r.F (fun _ : Word 2 => (0 : ℚ))
  have fiber := ParitySites.fiber L S F
  have count (X : Word l) (t : Bool) (u : Fin 3)
      (eq : (units r.loc X v + t.toNat) % 2 + t.toNat = u.val) :
      Function.update (units r.loc X) v u.val =
        units loc (ParitySites.project L (Fin.append X (fun _ : Fin 2 => t))) := by
    obtain ⟨rest,atv⟩ := site X t
    funext w
    by_cases h : w = v
    · subst w
      rw [Function.update_self]
      exact (atv.trans eq).symm
    rw [Function.update_of_ne h]
    exact (rest w h).symm
  refine ⟨⟨loc,S.image (ParitySites.project L),ParitySites.score L S F,
    ParitySites.exchange L (exchange_product r.exchange exchange_twins),?_,?_⟩⟩
  · rintro ⟨a,u⟩ ⟨ha,even⟩
    obtain ⟨X,hx,eq,le⟩ := r.read a ha
    change Even (cnt a v + u.val) at even
    rw [eq] at even
    obtain ⟨t,ht⟩ := twin_read _ _ even
    let W := Fin.append X (fun _ : Fin 2 => t)
    have fst : first W = X := by funext i; simp [first,W]
    have snd : second W = (fun _ => t) := by funext i; simp [second,W]
    have mem : W ∈ S := by
      rw [show S = product r.S twins from rfl,mem_product,fst,snd]
      exact ⟨hx,mem_image.mpr ⟨t,mem_univ _,rfl⟩⟩
    refine ⟨_,mem_image_of_mem _ mem,?_,le_trans ?_ (fiber.bound W mem)⟩
    · change Function.update (cnt a) v u.val = _
      rw [eq]
      exact count X t u ht
    · simpa only [F,sumScore,fst,add_zero] using le
  · intro Z hz
    obtain ⟨W,hw,rfl,sc⟩ := fiber.attained Z hz
    obtain ⟨hx,hy⟩ := (mem_product _ _ _).mp hw
    obtain ⟨a,ha,eq,le⟩ := r.write _ hx
    obtain ⟨t,_,ht⟩ := mem_image.mp hy
    obtain ⟨u,even,hu⟩ := twin_write (units r.loc (first W) v) t
    refine ⟨(a,u),⟨ha,?_⟩,?_,?_⟩
    · change Even (cnt a v + u.val)
      rwa [eq]
    · change Function.update (cnt a) v u.val = _
      rw [eq]
      have cc := count (first W) t u hu
      have decomp : Fin.append (first W) (second W) = W := Fin.append_castAdd_natAdd
      rw [ht,decomp] at cc
      exact cc
    · rw [← sc]
      simpa only [F,sumScore,add_zero] using le

end TriangleFree.Forest.Tag

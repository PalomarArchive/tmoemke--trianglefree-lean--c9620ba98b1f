-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalFlexBase
public import TriangleFree.RestoreExposure
public import TriangleFree.TurnsPath

@[expose] public section

/-!
Lift the auxiliary price motion through the local projection.
A neutral turn gives a common maximizing exterior with root zero.
Both path witnesses over that exterior therefore persist at the
endpoint even when some fees vanish there.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual TriangleFree.Restore

variable {m : ℕ} {S : Finset (Word m)} {F G H : Word m → ℝ}
    {f : Word m → Word m} {t : GateTrack m} {a b : Prices ℝ m}
    {A : Word m} {r : Roots m}

private theorem LocalShape.transport (shape : LocalShape S F f t a)
    (flex : t.Flex S F f) (roots : ∀ i, i ∈ r.roots ↔ t.atSlot i)
    (dom : r.S = S.image f) (eq : f A = r.X) (top : MaxWord S F A)
    (hf : FiberMax S F f G) (start : r.Good G) {τ : ℝ} (seg : r.Segment G a τ) :
    ∃ K : Word m → ℝ, LocalShape S K f t (Roots.wages a (r.price G) τ) ∧ t.Refs S K ∧
      MaxWord S K A ∧ (∀ U V, f U = f V → K U - F U = K V - F V) ∧
      FiberMax S K f (motion G (r.price G) τ) := by
  let K := fun U => F U + τ * pay (r.price G) (f U)
  have last : MaxWord (S.image f) (motion G (r.price G) τ) r.X := by
    rw [← dom]
    exact (seg.along τ seg.length.le le_rfl).best
  have hn : FiberMax S K f (motion G (r.price G) τ) := by
    refine ⟨fun U hu => add_le_add_left (hf.bound U hu) _,?_⟩
    intro V hv
    obtain ⟨U,hu,rfl,val⟩ := hf.attained V hv
    exact ⟨U,hu,rfl,by simp only [K,val,motion]⟩
  refine ⟨K,.move shape (fun i => τ * r.price G i) ?_ (fun _ _ => rfl),?_,?_,?_,hn⟩
  · intro U
    simp only [K,pay,Finset.mul_sum,mul_assoc]
  · intro i p z hp c
    have old : MaxWord (S.image f) G r.X := by rw [← dom]; exact start.best
    have stay : r.X i = true → ∃ j, Turn (S.image f) G r.X i j ∧
        rate (r.price G) r.X i + rate (r.price G) r.X j = 0 := by
      rw [← dom]
      exact r.neutral start ((roots i).mpr ⟨p,z,hp⟩)
    obtain ⟨Z,hz,now,off⟩ := surviving_zero (H := K) hf (fun _ _ => rfl) old last stay
    obtain ⟨V,hv,same,hz',hc⟩ := flex i p z hp Z hz off c
    exact ⟨V,same_fiber_step (G := fun W => τ * pay (r.price G) W)
      hz now hv same (fun _ _ => rfl),hz',hc⟩
  · refine ⟨top.1,fun U hu => (hn.bound U hu).trans ?_⟩
    rw [← eq] at last
    exact (last.2 _ (Finset.mem_image_of_mem f hu)).trans (by
      simp only [motion,(hf.tight top).2,K,le_refl])
  intro U V same
  simp only [K,same,add_sub_cancel_left]

private theorem route_live (roots : ∀ i, i ∈ r.roots ↔ t.atSlot i)
    (route : r.Route G a H b) : t.Live a := by
  intro i hi
  cases route with
  | last seg | more seg _ =>
    simpa only [Roots.wages,zero_mul,add_zero] using
      seg.inside 0 le_rfl seg.length i ((roots i).mpr hi)

theorem LocalShape.route (shape : LocalShape S F f t a) (refs : t.Refs S F) (live : t.Live a)
    (flex : ∀ F a, LocalShape S F f t a → t.Refs S F → t.Live a → t.Flex S F f)
    {r : Restore.Roots m} (roots : ∀ i, i ∈ r.roots ↔ t.atSlot i) (dom : r.S = S.image f)
    (eq : f A = r.X) (top : MaxWord S F A) (hf : FiberMax S F f G)
    (start : r.Good G) (route : r.Route G a H b) :
    ∃ K, LocalShape S K f t b ∧ t.Refs S K ∧ MaxWord S K A ∧
      ∀ U V, f U = f V → K U - F U = K V - F V := by
  induction route generalizing F with
  | last seg =>
    obtain ⟨K,h,w,x,e,_⟩ := shape.transport (flex _ _ shape refs live)
      roots dom eq top hf start seg
    exact ⟨K,h,w,x,e⟩
  | more seg tail ih =>
    obtain ⟨K,h,w,x,e,hn⟩ := shape.transport (flex _ _ shape refs live)
      roots dom eq top hf start seg
    obtain ⟨M,h',w',x',e'⟩ := ih h w (route_live roots tail) x hn
      (seg.along _ seg.length.le le_rfl)
    exact ⟨M,h',w',x',fun U V same => by linarith [e U V same,e' U V same]⟩

end TriangleFree.Search.Position

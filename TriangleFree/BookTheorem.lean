-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookInput

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}
variable {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    {f h u : ι → Fin n} {tag : ι → Option (Fin m)} {g : ι → ℚ} {s t : ι}
    {pages : Fin m → Finset G.Page} {q r : ι × ι}

variable {orig : ι → Option (Fin m)}

omit [DecidableEq ι] in
theorem BookInput.move_all (D : P.BookInput T own a b d A f h orig g pages)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange) :
    ∃ u tag, P.BookSlots T own a b A f h u tag g pages := by
  classical
  have one : ∀ s ∈ A, ∃ i z, P.Restores T (f s) i z ∧ P.Traced A orig s z (h s) i ∧
      ((h s = i ∧ g s ≤ P.face z) ∨
      (h s = b ∧ i = a ∧ g s + (P.assigned T own a - P.rho a b) ≤ P.face z)) :=
    fun s hs => D.choose R l ev hs
  have inhabited : Nonempty (Fin n) := ⟨a⟩
  choose! u tag info using one
  have both (s) (hs : s ∈ A) (t) (ht : t ∈ A) (ne : s ≠ t)
      (K : G.Page) (hk : K ∈ P.T) (r z) (sr : tag s = some r) (tz : tag t = some z)
      (hr : r ∈ K.val) (hz : z ∈ K.val) :
      tag s = orig s ∧ h s = u s := by
    obtain ⟨_,_,_,keep⟩ := (info s hs).2.1 r K sr hk hr
    obtain ⟨q,qt,qk,_⟩ := (info t ht).2.1 z K tz hk hz
    exact keep t ht ne q qt qk
  refine ⟨u,tag,D.fits,fun s hs => (info s hs).1,?_,fun s hs => (info s hs).2.2,D.listed,?_⟩
  · intro s hs t ht e se te
    by_contra ne
    obtain ⟨K,hk,ek⟩ : ∃ K ∈ P.T, e ∈ K.val := by
      rcases (info s hs).1 with ⟨ns,_⟩|⟨_,_,_,K,_,sg,H,hk,_,_⟩
      · rw [ns] at se
        contradiction
      obtain rfl := Option.some.inj (sg.symm.trans se)
      exact ⟨K,hk,H.turn.mem⟩
    have cs := both s hs t ht ne K hk _ _ se te ek ek
    have ct := both t ht s hs (Ne.symm ne) K hk _ _ te se ek ek
    exact ne (D.unique _ hs _ ht _ (cs.1.symm.trans se) (ct.1.symm.trans te))
  · intro s hs t ht w out i j e r z K H hk he sr tz
    have ne : s ≠ t := by
      rintro rfl
      exact H.F.apart H.H H.E.ne.symm (Option.some.inj (sr.symm.trans tz))
    obtain ⟨os,sh⟩ := both s hs t ht ne K hk _ _ sr tz H.swap.mem H.turn.mem
    obtain ⟨ot,th⟩ := both t ht s hs (Ne.symm ne) K hk _ _ tz sr H.turn.mem H.swap.mem
    exact ⟨sh,th,D.full s hs t ht w out _ _ _ _ _ _ H hk he (os.symm.trans sr) (ot.symm.trans tz)⟩

/-- Book upper bound on the original, unshifted argument list. Only
local incidence, payment, completion, parity and exterior feasibility
conditions are inputs. Spoke moves and the pairing are internal. -/
theorem BookInput.upper (D : P.BookInput T own a b d A f h orig g pages)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid (demand T f A) x) (miss : Blank (P.removed T) x.1)
    (p : Fin m → Bool)
    (cong : ∀ v, Even ((∑ i ∈ A, if h i = v then 1 else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (p e).toNat)) :
    P.pay x + (∑ i ∈ A, g i) + (∑ v ∈ T, P.assigned T own v) -
      (∑ i ∈ A, P.assigned T own (h i) / 2) +
      (∑ e ∈ P.treeEdges T, bit (p e) * (P.budget a b e / 2 -
        ∑ K ∈ pages e, P.pagePrice a b K)) ≤ P.opt 0 := by
  obtain ⟨_,_,slots⟩ := D.move_all R l ev
  exact slots.upper R l ev hx miss p cong

end TriangleFree.Forest.Model

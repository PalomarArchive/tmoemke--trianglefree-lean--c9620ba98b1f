-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveHitTurns
public import TriangleFree.LiveRoot

@[expose] public section

/-!
A shortest hit in the absence of a collision switches the two endpoint
disagreements and preserves all other wire statuses. The construction
uses the full network, including the copies at every active center.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

theorem Network.Walk.repair_bits {P : Type*} [DecidableEq P]
    {N : Network P} {p t : P} {k : ℕ} {T : Finset P}
    (w : N.Walk p t k T) (root : N.Root p) {b b' : P → Bool}
    (ok : ∀ z, N.ok z ↔ b z = b (N.mate z))
    (flip : ∀ z, b' z = if z ∈ T then !(b z) else b z) :
    (∀ z, b' z ≠ b' (N.mate z) ↔ ¬ N.ok z ∧ ¬ N.Root z ∧ z ≠ t ∧ z ≠ N.mate t) ∧
    ∀ z, ¬ N.ok z → ¬ N.Root z → z ≠ t → b' z = b z := by
  obtain ⟨hp,ht,target,inner⟩ := w.ends
  have roots (z) : N.Root z ↔ z = p ∨ z = N.mate p := by
    rcases root with rfl | rfl
    · rfl
    rw [N.inv]
    exact or_comm
  have off (z) (bad : ¬ N.ok z) (np : z ≠ p) (nt : z ≠ t) : z ∉ T :=
    fun m => bad (inner z m np nt).1
  have touched (z) (bad : ¬ N.ok z) (m : z ∈ T) : z = p ∨ z = t := by
    by_cases h : z = p
    · exact .inl h
    exact .inr (by_contra fun nt => off z bad h nt m)
  have repaired (z) (bad : ¬ N.ok z) (m : z ∈ T) : b' z = b' (N.mate z) := by
    have ne : N.mate z ≠ z := fun e => bad ((ok z).mpr (by rw [e]))
    have outside : N.mate z ∉ T := by
      intro mm
      have pair := touched _ (mt (N.paired z).mp bad) mm
      rcases touched z bad m with rfl | rfl
      · exact target.2 ((roots t).mpr (.inr (pair.resolve_left ne).symm))
      · exact target.2 ((roots _).mpr (.inr ((N.inv z).symm.trans
          (congrArg N.mate (pair.resolve_right ne)))))
    rw [flip,flip,ite_eq_left m,ite_eq_right outside]
    exact (by decide : ∀ a d : Bool, a ≠ d → (!a) = d) _ _ (mt (ok z).mpr bad)
  have paired (z) (hz : N.ok z) (m : z ∈ T) : N.mate z ∈ T :=
    (inner z m (fun e => root.bad (e ▸ hz)) (fun e => target.1 (e ▸ hz))).2
  refine ⟨fun z => ⟨fun h => ?_,?_⟩,fun z bad nr nt => ?_⟩
  · have bad : ¬ N.ok z := by
      intro hz
      have together : z ∈ T ↔ N.mate z ∈ T :=
        ⟨paired z hz,fun hm => by simpa only [N.inv z] using paired _ ((N.paired z).mpr hz) hm⟩
      exact h (by simp only [flip,together,(ok z).mp hz])
    have no : z ∉ T := fun m => h (repaired z bad m)
    have no' : N.mate z ∉ T := by
      intro m
      have eq := repaired _ (mt (N.paired z).mp bad) m
      rw [N.inv] at eq
      exact h eq.symm
    rw [roots]
    exact ⟨bad,not_or.mpr ⟨fun e => no (e.symm ▸ hp),fun e => no' (by rw [e,N.inv]; exact hp)⟩,
      fun e => no (e.symm ▸ ht),fun e => no' (by rw [e,N.inv]; exact ht)⟩
  · rintro ⟨bad,nr,nt,nm⟩
    rw [roots] at nr
    have no := off z bad (not_or.mp nr).1 nt
    have avoid (q) (h : z ≠ N.mate q) : N.mate z ≠ q :=
      fun e => h ((N.inv z).symm.trans (congrArg N.mate e))
    have no' := off _ (mt (N.paired z).mp bad) (avoid _ (not_or.mp nr).2) (avoid _ nm)
    rw [flip,flip,ite_eq_right no,ite_eq_right no']
    exact mt (ok z).mpr bad
  · rw [flip,ite_eq_right (off z bad (fun e => nr (e.symm ▸ root)) nt)]

namespace Position
variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)}

theorem live_hit_full (hit : (X.net a bad).Hit) (clear : ¬ (X.net a bad).Collision) :
    ∃ U c, ∃ act : Active X.L X.S X.G X.p U c, ∃ t,
      (X.net a bad).Target t ∧
      (∀ z, (X.refresh act).bits z ≠ (X.refresh act).bits (X.L.mate z) ↔
        ¬ (X.net a bad).ok z ∧ ¬ (X.net a bad).Root z ∧ z ≠ t ∧ z ≠ X.L.mate t) ∧
      (X.refresh act).value = X.value ∧ (X.Witnessed → (X.refresh act).Witnessed) ∧
      ∀ z, ¬ (X.net a bad).ok z → ¬ (X.net a bad).Root z → z ≠ t →
        (X.refresh act).bits z = X.bits z := by
  obtain ⟨p,t,k,T,root,w,short⟩ := hit.shortest
  have ord := w.ordered clear (.start root) short
  obtain ⟨U,c,act,flip⟩ := X.switch_ordered ord rfl
  have repair := w.repair_bits root (fun _ => Iff.rfl) flip
  exact ⟨U,c,act,t,w.ends.2.2.1,repair.1,(X.stable_switch act).1,
    (X.stable_switch act).2,repair.2⟩

theorem live_hit (hit : (X.net a bad).Hit) (clear : ¬ (X.net a bad).Collision) :
    ∃ U c, ∃ act : Active X.L X.S X.G X.p U c, ∃ t,
      (X.net a bad).Target t ∧
      (∀ z, (X.refresh act).bits z ≠ (X.refresh act).bits (X.L.mate z) ↔
        ¬ (X.net a bad).ok z ∧ ¬ (X.net a bad).Root z ∧ z ≠ t ∧ z ≠ X.L.mate t) ∧
      (X.refresh act).value = X.value ∧ (X.Witnessed → (X.refresh act).Witnessed) := by
  obtain ⟨U,c,act,t,target,repair,val,h,_⟩ := X.live_hit_full hit clear
  exact ⟨U,c,act,t,target,repair,val,h⟩

end Position
end TriangleFree.Search

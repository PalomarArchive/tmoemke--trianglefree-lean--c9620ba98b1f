-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapFree

@[expose] public section

/-!
Choose positive prices in the swapped order with exactly the same two
frozen increments. The new center can be given a unit price before the
second contraction because none of its marks will be used there.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

variable {n m k j : ℕ} {L M : Layout (Port n m)} {T : L.Round k}
    {S : M.Round j} {p q u v : Port n m → ℝ}

theorem add_unit (R : L.Round j) (pos : 0 < j)
    (split : R.Retains pos p q) (paid : ∀ a, L.marked a → 0 < p a) :
    ∃ b, Funded (R.next pos) b ∧ (∀ a, (R.next pos).marked a → 0 < b a) ∧
      ∀ a, R.Clear a → b a = p a := by
  let b (a) := if a ∈ R.fresh then (1 : ℝ) else q a
  have keep (a) (h : R.Clear a) : b a = p a := by
    rw [show b a = q a from ite_eq_right h.2, split.keep a h.1 h.2]
  have live (a) (h : (R.next pos).marked a) : 0 < b a := by
    obtain ⟨g,hg,ha⟩ := h
    rcases (R.mem_next pos).mp hg with rfl | old
    · simp [b,ha]
    rw [keep a (R.clear_untouched old ha)]
    exact paid a ⟨_,(R.mem_untouched.mp old).1,ha⟩
  refine ⟨b,⟨(R.next pos).legal_of_constant ?_ ?_,fun a h => (live a h).le⟩,live,keep⟩
  · intro g hg a ha d hd
    rcases (R.mem_next pos).mp hg with rfl | old
    · simp [b,ha,hd]
    have aa := R.clear_untouched old ha
    have dd := R.clear_untouched old hd
    simp only [b,ite_eq_right aa.2,ite_eq_right dd.2]
    exact ((R.next pos).legal_iff.mp split.next.legal).1 g ((R.mem_next pos).mpr (.inr old)) a ha d hd
  intro a off
  have no (x) (h : ¬(R.next pos).marked x) : x ∉ R.fresh :=
    fun hx => h ⟨_,(R.mem_next pos).mpr (.inl rfl),hx⟩
  have other : ¬(R.next pos).marked ((R.next pos).wire a) :=
    fun e => off (((R.next pos).inv a).symm.trans ((R.next pos).marked_fixed e) ▸ e)
  simp only [b,ite_eq_right (no a off),ite_eq_right (no _ other)]
  exact ((R.next pos).legal_iff.mp split.next.legal).2 a off

theorem swap_prices {h : 0 < k} {i : 0 < j} (first : T.Retains h p q)
    (second : S.Retains i u v) (layout : M = T.next h)
    (paid : ∀ a, L.marked a → 0 < p a) (live : ∀ a, M.marked a → 0 < u a)
    (sep : ∀ a, T.Clear a ∨ S.Clear a)
    {R : L.Round j} {Q : (R.next i).Round k}
    (back : S.SameVisit R) (fwd : T.SameVisit Q) :
    ∃ a b c d, Funded L a ∧ (∀ x, L.marked x → 0 < a x) ∧ R.Retains i a b ∧
      a - b = u - v ∧ Funded (R.next i) c ∧ (∀ x, (R.next i).marked x → 0 < c x) ∧
      Q.Retains h c d ∧ c - d = p - q := by
  have orig : Funded L p := by
    have lifted := T.funded_before h rfl first.next first.dropped
    have e : p - q + q = p := sub_add_cancel _ _
    rw [← e]
    exact ⟨L.legal_add first.old.legal lifted.legal,
      fun x hx => add_nonneg (first.old.nonneg _ hx) (lifted.nonneg _ hx)⟩
  have sf : Funded L (u-v) := T.funded_before h layout second.old
    (fun x no => second.uncharged x ((sep x).resolve_left no))
  obtain ⟨b,rb⟩ := R.retain i orig
  have keep := R.funded_before i rfl rb.next rb.dropped
  let a := u - v + b
  have ap (x) (hx : L.marked x) : 0 < a x := by
    change 0 < (u-v) x + b x
    by_cases clear : R.Clear x
    · rw [second.uncharged x ((back.clear _).mpr clear),zero_add,rb.keep _ clear.1 clear.2]
      exact paid _ hx
    have no : ¬ S.Clear x := mt (back.clear x).mp clear
    have tx := (sep x).resolve_right no
    have mx : M.marked x := by
      obtain ⟨g,hg,mem⟩ := hx
      have stay : g ∈ T.untouched := not_not.mp fun gone => T.touched_full hg gone mem tx
      rw [layout]
      exact ⟨g,(T.mem_next h).mpr (.inr stay),mem⟩
    rw [Pi.sub_apply,second.dropped x no,sub_zero,rb.dropped _ clear,add_zero]
    exact live _ mx
  have eq : a - b = u - v := add_sub_cancel_right _ _
  have ab : R.Retains i a b := by
    refine ⟨by rw [eq]; exact sf,rb.next,rb.hidden,rb.fresh,fun x z no => ?_⟩
    change b x = (u-v) x + b x
    rw [second.uncharged x ((back.clear _).mpr ⟨z,no⟩),zero_add]
  obtain ⟨c,cf,cp,same⟩ := R.add_unit i rb paid
  obtain ⟨d,cd⟩ := Q.retain h cf
  refine ⟨a,b,c,d,⟨L.legal_add sf.legal keep.legal,fun _ H => (ap _ H).le⟩,ap,
    ab,eq,cf,cp,cd,?_⟩
  funext x
  by_cases clear : T.Clear x
  · rw [cd.uncharged x ((fwd.clear x).mp clear),first.uncharged x clear]
  rw [Pi.sub_apply,Pi.sub_apply,cd.dropped x (mt (fwd.clear x).mpr clear),first.dropped x clear,
    same x ((back.clear x).mp ((sep x).resolve_left clear))]

end TriangleFree.Search.Layout.Round

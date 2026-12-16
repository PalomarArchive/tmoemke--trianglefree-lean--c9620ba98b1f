-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Compress

@[expose] public section

/-!
The dual upper bound does not jump at a contraction. Untouched
centers keep their charges. At an absorbed center the full previous
charge is frozen, even if some marks survive as inherited marks.
-/
namespace TriangleFree.Search.Stored
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {L : Layout (Port n m)} {S D : Domain n m}
    {G K : Table n m ℝ} {H : Family n m} {p q : Port n m → ℝ}
    {A : Assignment n m} {c : Port n m → Bool}
    (B : Stored W D K L S G H) (T : L.Round k)
    (ok : T.Allowed A c S (shift G p)) (now : Active L S G p A c)
    (funds : T.Retains ok.pos p q) (F : B.Payment (p-q)) (P : B.Payment p)
    (B' : Stored W D K (T.next ok.pos) (T.dom A S) (T.frozenScore A S G p q)
      (insert (T.newRow B A c) H))
    (labeq : B'.frame.lab = T.renew B.frame.lab (directions A c))
    (frozen : ∀ r ∈ H, B'.fee r = F.fee r) (P' : B'.Payment q)

include funds labeq frozen

theorem same_fees :
    (∀ r ∈ H, P'.fee r = P.fee r) ∧ P'.fee (T.newRow B A c) = 0 := by
  classical
  have fresh : T.newRow B A c ∉ H :=
    T.fresh_new B.frame (directions A c) ok.pos ok.gate ok.across ok.last
  have labels (g) (hg : g ∈ T.untouched) : g.image B'.frame.lab = g.image B.frame.lab := by
    rw [labeq]
    exact Finset.image_congr fun _ ha =>
      T.renew_away _ _ (T.untouched_away hg ha)
  have inserted : T.newRow B A c = T.fresh.image B'.frame.lab := by
    rw [labeq]
    rfl
  constructor
  · intro r hr
    by_cases active : ∃ g ∈ T.untouched, g.image B.frame.lab = r
    · obtain ⟨g,hg,rfl⟩ := active
      have old := (T.mem_untouched.mp hg).1
      obtain ⟨a,ha⟩ := L.present g old
      have live := P'.live g ((T.mem_next ok.pos).mpr (.inr hg)) a ha
      rw [labels g hg] at live
      rw [live,P.live g old a ha]
      exact funds.keep _ (T.untouched_away hg ha) fun h =>
        Finset.disjoint_left.mp (T.fresh_apart hg) h ha
    have inactive (g) (hg : g ∈ (T.next ok.pos).groups) : g.image B'.frame.lab ≠ r := by
      rcases (T.mem_next ok.pos).mp hg with rfl | old
      · rw [← inserted]
        exact fun h => fresh (h.symm ▸ hr)
      rw [labels g old]
      exact fun h => active ⟨g,old,h⟩
    rw [P'.fixed r (Finset.mem_insert_of_mem hr) inactive,frozen r hr]
    by_cases previous : ∃ g ∈ L.groups, g.image B.frame.lab = r
    · obtain ⟨g,hg,rfl⟩ := previous
      have absorbed : ¬∀ i, T.visit i ≠ some g := fun all =>
        active ⟨g,T.mem_untouched.mpr ⟨hg,all⟩,rfl⟩
      obtain ⟨i,hi⟩ := not_forall.mp absorbed
      obtain ⟨_,a,ha,_,_,hl,_⟩ := T.center i g (not_not.mp hi)
      have hidden : ¬ T.away a := fun h =>
        ((T.away_clone ⟨g,hg,ha⟩).mp h i).1 hl.symm
      rw [F.live g hg a ha,P.live g hg a ha,Pi.sub_apply,funds.hidden a hidden,sub_zero]
    have old (g) (hg : g ∈ L.groups) : g.image B.frame.lab ≠ r :=
      fun h => previous ⟨g,hg,h⟩
    rw [F.fixed r hr old,P.fixed r hr old]
  obtain ⟨a,ha⟩ := T.fresh_nonempty ok.pos
  refine (congrArg P'.fee inserted).trans ?_
  rw [P'.live _ ((T.mem_next ok.pos).mpr (.inl rfl)) a ha,funds.fresh _ ha]

include now in
theorem same_bound :
    eval (T.project A A) (shift (T.frozenScore A S G p q) q) -
      ∑ r ∈ insert (T.newRow B A c) H, P'.fee r =
    eval A (shift G p) - ∑ r ∈ H, P.fee r := by
  have fresh : T.newRow B A c ∉ H :=
    T.fresh_new B.frame (directions A c) ok.pos ok.gate ok.across ok.last
  obtain ⟨old,zero⟩ := B.same_fees T ok funds F P B' labeq frozen P'
  rw [Finset.sum_insert fresh,zero,zero_add,Finset.sum_congr rfl old]
  exact congrArg (fun x => x - ∑ r ∈ H, P.fee r)
    (Finset.sum_congr rfl fun v _ =>
      ((T.freeze_score A S G p q funds.hidden v).tight (now.peak v)).2)

end TriangleFree.Search.Stored

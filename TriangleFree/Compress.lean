-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Funded
public import TriangleFree.BuildRound
public import TriangleFree.LiveCount

@[expose] public section

/-!
One complete contraction on the original instance. A visit can be
a real site or an absorption. The only required local operations
are tight turns at the current prices.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {L : Layout (Port n m)} {S D : Domain n m}
    {G K : Table n m ℝ} {H : Family n m} {p q : Port n m → ℝ}
    {A : Assignment n m} {c : Port n m → Bool}

structure Active (L : Layout (Port n m)) (S : Domain n m) (G : Table n m ℝ)
    (p : Port n m → ℝ) (A : Assignment n m) (c : Port n m → Bool) : Prop where
  funds : Funded L p
  peak : ∀ v, MaxWord (S v) (shift G p v) (A v)
  single : ∀ g ∈ L.groups, ∃! a, a ∈ g ∧ c a = true

namespace Layout.Round
variable (T : L.Round k)

structure Allowed (A : Assignment n m) (c : Port n m → Bool)
    (S : Domain n m) (J : Table n m ℝ) : Prop where
  pos : 0 < k
  last : T.Last (directions A c)
  turns : ∀ i, L.turn (Link S J A) (directions A c) (T.C.left i) (T.C.right i)
  survive : ∀ g ∈ L.groups, ∀ a ∈ g, T.away a → A a.1 a.2 = c a

namespace Allowed
variable {T} (ok : T.Allowed A c S G)

include ok

theorem gate : T.AtGates := by
  intro i u v hl hr
  have t := ok.turns i
  rw [hl,hr] at t
  exact (show Link S G A u v from t).1

theorem across : T.Across (directions A c) := by
  intro i u v hl hr
  have t := ok.turns i
  rw [hl,hr] at t
  obtain ⟨_,_,_,_,ne⟩ := t
  exact ne

end Allowed

noncomputable def newRow (B : Stored W D K L S G H) (A : Assignment n m) (c : Port n m → Bool) :=
  T.fresh.image (T.renew B.frame.lab (directions A c))

noncomputable def frozenScore (A : Assignment n m) (S : Domain n m) (G : Table n m ℝ)
    (p q : Port n m → ℝ) := T.score A S (shift G (p-q))

/-- Prices that remain live after the step, together with the
restrictions ensuring that no inherited charge is counted twice. -/
structure Retains (pos : 0 < k) (p q : Port n m → ℝ) : Prop where
  old : Funded L (p-q)
  next : Funded (T.next pos) q
  hidden : ∀ a, ¬T.away a → q a = 0
  fresh : ∀ a ∈ T.fresh, q a = 0
  keep : ∀ a, T.away a → a ∉ T.fresh → q a = p a

theorem retain (pos : 0 < k) (hp : Funded L p) : ∃ q, T.Retains pos p q := by
  obtain ⟨q,hf,hq,hid,z,keep,nf,nq⟩ := T.freeze pos hp.legal hp.nonneg
  exact ⟨q,⟨hf,nf⟩,⟨hq,nq⟩,hid,z,keep⟩

theorem new_active (ok : T.Allowed A c S (shift G p)) (now : Active L S G p A c)
    (funds : T.Retains ok.pos p q) (r) (hr : r ∈ T.fresh) :
    ∃ c', Active (T.next ok.pos) (T.dom A S) (T.frozenScore A S G p q) q
      (T.project A A) c' ∧
      (∀ a, (T.next ok.pos).marked a → (T.project A A a.1 a.2 ≠ c' a ↔ a = r)) ∧
      ∀ g ∈ T.untouched, ∀ a ∈ g, c' a = c a := by
  obtain ⟨c',single,one,keep⟩ := T.install_center ok.pos A ok.gate c now.single
    ok.across ok.survive r hr
  exact ⟨c',⟨funds.next,fun v =>
    ((T.freeze_score A S G p q funds.hidden v).tight (now.peak v)).1,single⟩,one,keep⟩

end Layout.Round

namespace Stored
variable (B : Stored W D K L S G H) (T : L.Round k)

theorem compress (ok : T.Allowed A c S (shift G p)) (now : Active L S G p A c)
    (funds : T.Retains ok.pos p q) (F : B.Payment (p-q)) :
    ∃ B' : Stored W D K (T.next ok.pos) (T.dom A S) (T.frozenScore A S G p q)
        (insert (T.newRow B A c) H),
      B'.f = T.mapped A B.f ∧ B'.frame.lab = T.renew B.frame.lab (directions A c) ∧
      B'.π = F.π ∧ (∀ r ∈ H, B'.fee r = F.fee r) ∧
      priced K (insert (T.newRow B A c) H) B'.π B'.fee = priced K H F.π F.fee := by
  let b := directions A c
  obtain ⟨E,labeq⟩ := T.update B.frame b ok.pos ok.gate ok.across ok.last A (fun _ => rfl)
  let r := T.newRow B A c
  have fresh : r ∉ H := T.fresh_new B.frame b ok.pos ok.gate ok.across ok.last
  let fee (s : Row n m) := if s = r then (0 : ℝ) else F.fee s
  have keep (s) (hs : s ∈ H) : fee s = F.fee s :=
    ite_eq_right (fun (e : s = r) => fresh (e ▸ hs))
  have eq : priced K (insert r H) F.π fee = priced K H F.π F.fee := by
    funext v X
    rw [priced,priced,Finset.sum_insert fresh,show fee r = 0 by simp [fee],zero_mul,zero_add]
    congr 1
    exact Finset.sum_congr rfl fun s hs => by rw [keep s hs]
  have reg := T.regular_next ok.pos ok.gate ok.last (T.certify now.peak ok.turns)
    (B.upper now.funds.legal)
  refine ⟨⟨T.mapped A B.f,E,T.preserved_next ok.pos A B.original,?_,F.π,F.anti,
    fee,?_,?_,?_,T.exchange A S _ (shift_exchange B.exchange (p-q)),
    T.freeze_regular A S G p q funds.hidden ok.pos funds.next.legal reg⟩,rfl,labeq,rfl,keep,eq⟩
  · intro v
    rw [Layout.Round.dom,B.dom,Finset.image_image]
    rfl
  · intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · simp [fee,h,r]
    rw [keep s h]
    exact F.nonneg s h
  · intro g hg
    rw [labeq]
    rcases (T.mem_next ok.pos).mp hg with h | old
    · rw [h]
      exact ite_eq_left rfl
    have oldg := (T.mem_untouched.mp old).1
    have same : g.image (T.renew B.frame.lab b) = g.image B.frame.lab :=
      Finset.image_congr fun _ ha => T.renew_away B.frame.lab b (T.untouched_away old ha)
    obtain ⟨a,ha⟩ := L.present g oldg
    rw [same,keep _ (B.frame.old g oldg),F.live g oldg a ha,Pi.sub_apply,
      funds.keep a (T.untouched_away old ha)
        (fun m => Finset.disjoint_left.mp (T.fresh_apart old) m ha),sub_self]
  intro v
  rw [eq]
  have localMax := T.fiber A S (shift G (p-q)) v
  rw [B.dom v] at localMax
  exact (F.fiber v).comp localMax

end Stored
end TriangleFree.Search

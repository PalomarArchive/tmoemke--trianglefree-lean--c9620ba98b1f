-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBefore
public import TriangleFree.CertBatchKeep

@[expose] public section

/-!
For a block whose new rows all survive, the linear part of the score
is transported exactly after deleting terminal prices at all its
visits. No additional frozen fee can accrue at a surviving mark.
A right child, once erased, cannot receive a linear charge either.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y Z : Cut W D K} {T : X.L.Round k} {r : Port n m}
    {L J : Fin n → List (ParitySite m)} {R S : List (Row n m)}
    {p q : Port n m → ℝ}

theorem Fragment.pull (h : P.Fragment X L R) (q : Port n m → ℝ) :
    ∃ p, P.Pull X L R p q := by
  induction h generalizing q with
  | start => exact ⟨q,.start⟩
  | move _ act ih =>
    obtain ⟨p,hp⟩ := ih q
    exact ⟨p,.move hp act⟩
  | @push X Y L R i T r _ pos step ih =>
    obtain ⟨p,hp⟩ := ih (X.before T Y q)
    exact ⟨p,.push hp pos step⟩

theorem Pull.fragment (h : P.Pull X L R p q) : P.Fragment X L R := by
  induction h with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ pos step ih => exact .push ih pos step

theorem Pull.append {r : Port n m → ℝ} (h : X.Pull Y L R p q) (t : Y.Pull Z J S q r) :
    X.Pull Z (fun v => L v ++ J v) (R ++ S) p r := by
  induction t with
  | start => simpa
  | move _ act ih => exact .move (ih h) act
  | push _ pos step ih => simpa only [List.append_assoc] using Pull.push (ih h) pos step

noncomputable def trim (L : Fin n → List (ParitySite m)) (q : Port n m → ℝ)
    (a : Port n m) : ℝ :=
  if ∃ s ∈ L a.1, a.2 = s.i ∨ a.2 = s.j then 0 else q a

theorem trim_zero {v : Fin n} {s : ParitySite m} (hs : s ∈ L v) (q : Port n m → ℝ) :
    trim L q (v,s.i) = 0 ∧ trim L q (v,s.j) = 0 :=
  ⟨ite_eq_left ⟨s,hs,.inl rfl⟩,ite_eq_left ⟨s,hs,.inr rfl⟩⟩

theorem trim_away {v : Fin n} {i : Fin m} (h : ∀ s ∈ L v, i ≠ s.i ∧ i ≠ s.j)
    (q : Port n m → ℝ) : trim L q (v,i) = q (v,i) :=
  ite_eq_right (fun ⟨s,hs,e⟩ => (not_or.mpr (h s hs)) e)

private theorem Step.prev_live (step : X.Step T Y r) (prev : P.Fragment X L R)
    (live : ∀ b ∈ R, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = b) :
    ∀ b ∈ R, ∃ g ∈ T.untouched, g.image X.B.frame.lab = b := by
  intro b hb
  obtain ⟨g,hg,e⟩ := live b hb
  have stay := step.untouched_of_old hg (by
    rw [e,prev.rows]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
  exact ⟨g,stay,(Finset.image_congr (step.stable_label stay)).trans e⟩

private theorem Step.kept_group (step : X.Step T Y r) (prev : P.Fragment X L R)
    (live : ∀ b ∈ R, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = b)
    {g : Finset (Port n m)} (hg : g ∈ X.L.groups)
    (row : g.image X.B.frame.lab ∈ R) : g ∈ T.untouched := by
  obtain ⟨h,hh,eq⟩ := step.prev_live prev live _ row
  have same : g = h := by
    obtain ⟨a,ha⟩ := X.L.present _ hg
    have hit := Finset.mem_image_of_mem X.B.frame.lab ha
    rw [← eq] at hit
    obtain ⟨b,hb,same⟩ := Finset.mem_image.mp hit
    have h' := (T.mem_untouched.mp hh).1
    obtain rfl := X.B.frame.inj _ _ (X.L.live_mark h' hb) (X.L.live_mark hg ha) same
    exact by_contra fun ne => Finset.disjoint_left.mp (X.L.apart _ hg _ h' ne) ha hb
  subst h
  exact hh

theorem Fragment.live_sites (hist : P.Fragment X L R)
    (live : ∀ b ∈ R, ∃ g ∈ X.L.groups, g.image X.B.frame.lab = b)
    (v : Fin n) (s : ParitySite m) (hs : s ∈ L v) :
    (∃ g ∈ X.L.groups, g.image X.B.frame.lab ∈ R ∧ (v,s.i) ∈ g) ∧ ¬ X.L.live (v,s.j) := by
  induction hist with
  | start => simp at hs
  | move _ _ ih => exact ih live hs
  | @push U V J S i T r prev pos step ih =>
    rcases List.mem_append.mp hs with old | new
    · have stay := step.prev_live prev (fun b hb => live b (List.mem_append_left _ hb))
      obtain ⟨⟨g,hg,row,mem⟩,dead⟩ := ih (fun b hb => by
        obtain ⟨g,hg,e⟩ := stay b hb
        exact ⟨g,(T.mem_untouched.mp hg).1,e⟩) old
      have hh := step.kept_group prev
        (fun b hb => live b (List.mem_append_left _ hb)) hg row
      refine ⟨⟨g,step.untouched_group hh,List.mem_append_left _ ?_,mem⟩,?_⟩
      · rw [← Finset.image_congr (step.stable_label hh)]
        exact row
      rw [step.layout,T.live_next]
      exact fun h => dead h.1
    obtain ⟨j,l,h,_⟩ := T.mem_sites U.A new
    refine ⟨⟨T.fresh,step.fresh_group,List.mem_append_right _ ?_,T.fresh_of_left l⟩,?_⟩
    · rw [step.labels]
      exact List.mem_singleton.mpr rfl
    rw [step.layout,T.live_next]
    exact fun z => z.2 j h


private theorem Step.old_zero (step : X.Step T Y r) (prev : P.Fragment X L R)
    (live : ∀ b ∈ R, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = b)
    {v : Fin n} {s : ParitySite m} (hs : s ∈ L v) :
    (X.p - Y.p) (v,s.i) = 0 ∧ (X.p - Y.p) (v,s.j) = 0 := by
  obtain ⟨⟨g,hg,row,mem⟩,dead⟩ := prev.live_sites (fun b hb => by
    obtain ⟨j,hj,e⟩ := step.prev_live prev live b hb
    exact ⟨j,(T.mem_untouched.mp hj).1,e⟩) v s hs
  refine ⟨step.frozen_off (step.kept_group prev live hg row) mem,?_⟩
  rw [Layout.live_iff,not_or,not_not] at dead
  have skew := (X.L.legal_iff.mp step.prices.old.legal).2 (v,s.j) dead.1
  rw [dead.2] at skew
  linarith

theorem Step.trim_before (step : X.Step T Y r) (prev : P.Fragment X L R)
    (live : ∀ b ∈ R, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = b) (q : Port n m → ℝ) :
    trim L (X.before T Y q) = (X.p - Y.p) + trim (fun v => L v ++ T.sites X.A v) q := by
  funext a
  rcases a with ⟨v,i⟩
  rw [Pi.add_apply]
  by_cases old : ∃ s ∈ L v, i = s.i ∨ i = s.j
  · obtain ⟨s,hs,rfl | rfl⟩ := old
    · rw [(trim_zero hs _).1,(step.old_zero prev live hs).1,
        (trim_zero (L := fun v => L v ++ T.sites X.A v) (List.mem_append_left _ hs) _).1,zero_add]
    rw [(trim_zero hs _).2,(step.old_zero prev live hs).2,
      (trim_zero (L := fun v => L v ++ T.sites X.A v) (List.mem_append_left _ hs) _).2,zero_add]
  rw [trim_away (L := L) (v := v) (i := i)
    (fun s hs => not_or.mp (fun h => old ⟨s,hs,h⟩))]
  simp only [before,Pi.add_apply]
  by_cases away : T.away (v,i)
  · rw [ite_eq_left away,trim_away]
    intro s hs
    rcases List.mem_append.mp hs with prior | new
    · exact not_or.mp (fun h => old ⟨s,prior,h⟩)
    obtain ⟨j,l,h,_⟩ := T.mem_sites X.A new
    exact ⟨fun e => (away j).1 (by rw [l,e]),fun e => (away j).2 (by rw [h,e])⟩
  rw [ite_eq_right away]
  obtain ⟨s,hs,e⟩ := step.site_of_used away
  have zero := trim_zero (L := fun v => L v ++ T.sites X.A v)
    (v := v) (List.mem_append_right _ hs) q
  rcases e with rfl | rfl
  · rw [zero.1]
  rw [zero.2]

theorem Pull.raw (h : P.Pull Y L R p q)
    (live : ∀ b ∈ R, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = b)
    (v : Fin n) (U : Word m) :
    priced K Y.H Y.B.π Y.B.fee v U + priceScore (trim L q) v (Y.B.f v U) =
      priced K P.H P.B.π P.B.fee v U + priceScore p v (P.B.f v U) := by
  induction h with
  | start =>
    have eq (p : Port n m → ℝ) : trim (fun _ => []) p = p := by
      funext a
      simp [trim]
    rw [eq]
  | move _ _ ih => exact ih live
  | @push X Y L R p q i T r prev pos step ih =>
    have old : ∀ b ∈ R, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = b :=
      fun b hb => live b (List.mem_append_left _ hb)
    have earlier := ih (fun b hb => by
      obtain ⟨g,hg,e⟩ := step.prev_live prev.fragment old b hb
      exact ⟨g,(T.mem_untouched.mp hg).1,e⟩)
    let d := trim (fun v => L v ++ T.sites X.A v) q
    have hide (a) (ha : ¬T.away a) : d a = 0 := by
      rcases a with ⟨w,j⟩
      obtain ⟨s,hs,e⟩ := step.site_of_used ha
      exact ite_eq_left ⟨s,List.mem_append_right _ hs,e⟩
    rw [← earlier,step.trim_before prev.fragment old,step.raw,step.sites]
    simp only [Layout.Round.mapped,Function.comp_apply]
    rw [T.price_outside X.A d hide]
    simp only [priceScore,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_assoc]
    rfl

end TriangleFree.Search.Cut

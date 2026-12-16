-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertFragment
public import TriangleFree.CertDecodeDormant
public import TriangleFree.CertHeight

@[expose] public section

/-!
The rows of a level all survive until the end of that level. In
particular each real visit keeps a mark and a dormant coordinate,
and no two real visits of the level can share an argument.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open Position (GateKey)

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P U V : Cut W D K} {Z : Position W D K}
    {T : X.L.Round k} {r : Port n m} {S : U.L.Round j} {s : Port n m}
    {π : Fin n → Finset (GateKey m)} {L : Fin n → List (ParitySite m)}
    {R : List (Row n m)} {H : ℝ} {g : Finset (Port n m)}

theorem Step.untouched_of_tie (step : X.Step T Y r) (pos : X.Positive)
    (tail : Y.GateStack π Z.cut) (hg : g ∈ X.L.groups)
    (tie : Z.rowHeight (g.image X.B.frame.lab) = Z.rowHeight (T.newRow X.B X.A X.c)) :
    g ∈ T.untouched := by
  by_contra gone
  obtain ⟨a,ha⟩ := X.L.present _ hg
  have eq := step.height_absorbed tail hg gone ha
  exact (add_lt_add_left (pos a ⟨_,hg,ha⟩) (Z.rowHeight (T.newRow X.B X.A X.c))).ne
    (by simpa only [zero_add] using tie.symm.trans eq)

theorem Fragment.tied_keep (hist : X.Fragment Y L R)
    (tail : Y.GateStack (fun _ => Finset.univ) Z.cut)
    (height : ∀ a ∈ R, Z.rowHeight a = H)
    (active : g ∈ X.L.groups) (tie : Z.rowHeight (g.image X.B.frame.lab) = H) :
    g ∈ Y.L.groups ∧ g.image X.B.frame.lab = g.image Y.B.frame.lab := by
  induction hist with
  | start => exact ⟨active,rfl⟩
  | move _ act ih => exact ih ((GateStack.move .start act).append tail) height
  | @push A B J Q i C p _ pos step ih =>
    obtain ⟨hg,eq⟩ := ih
      ((GateStack.push .start step (fun _ _ _ => Finset.mem_univ _)).append tail)
      (fun a ha => height a (List.mem_append_left _ ha))
    have top := height _ (List.mem_append_right Q List.mem_cons_self)
    have stay := step.untouched_of_tie pos tail hg ((eq ▸ tie : Z.rowHeight (g.image A.B.frame.lab) = H).trans top.symm)
    exact ⟨step.untouched_group stay,eq.trans (Finset.image_congr (step.stable_label stay))⟩

theorem Fragment.tied_rows (hist : X.Fragment Y L R)
    (tail : Y.GateStack (fun _ => Finset.univ) Z.cut)
    (height : ∀ a ∈ R, Z.rowHeight a = H) :
    ∀ a ∈ R, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = a := by
  induction hist with
  | start => simp
  | move _ act ih => exact ih ((GateStack.move .start act).append tail) height
  | @push A B J Q i C p _ pos step ih =>
    intro a ha
    rcases List.mem_append.mp ha with old | new
    · obtain ⟨g,hg,rfl⟩ := ih
        ((GateStack.push .start step (fun _ _ _ => Finset.mem_univ _)).append tail)
        (fun a ha => height a (List.mem_append_left _ ha)) a old
      have top := height _ (List.mem_append_right Q List.mem_cons_self)
      have stay := step.untouched_of_tie pos tail hg ((height _ ha).trans top.symm)
      exact ⟨g,step.untouched_group stay,(Finset.image_congr (step.stable_label stay)).symm⟩
    obtain rfl := List.mem_singleton.mp new
    exact ⟨C.fresh,step.fresh_group,by rw [step.labels]; rfl⟩

theorem Fragment.tied_sites (hist : X.Fragment Y L R)
    (tail : Y.GateStack (fun _ => Finset.univ) Z.cut)
    (height : ∀ a ∈ R, Z.rowHeight a = H) :
    (∀ v, (L v).Pairwise ParitySite.Apart) ∧
      (∀ v, ∀ a ∈ L v, ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab ∈ R ∧
        (v,a.i) ∈ g ∧ Position.Dormant (Y.B.f v) a.j) := by
  induction hist with
  | start => simp
  | move _ act ih => exact ih ((GateStack.move .start act).append tail) height
  | @push A B J Q i C p _ pos step ih =>
    obtain ⟨pair,marks⟩ := ih
      ((GateStack.push .start step (fun _ _ _ => Finset.mem_univ _)).append tail)
      (fun a ha => height a (List.mem_append_left _ ha))
    have top := height _ (List.mem_append_right Q List.mem_cons_self)
    have stay (g) (hg : g ∈ A.L.groups) (inQ : g.image A.B.frame.lab ∈ Q) :=
      step.untouched_of_tie pos tail hg ((height _ (List.mem_append_left _ inQ)).trans top.symm)
    constructor
    · intro v
      refine List.pairwise_append.mpr ⟨pair v,C.sites_pairwise A.A v,?_⟩
      intro a ha b hb
      obtain ⟨g,hg,mem,hp,off⟩ := marks v a ha
      obtain ⟨u,l,r,_⟩ := C.mem_sites A.A hb
      have away (i : Fin m) (h : C.away (v,i)) : i ≠ b.i ∧ i ≠ b.j := by
        obtain ⟨x,y⟩ := h u
        rw [l] at x
        rw [r] at y
        exact ⟨fun e => x (by rw [e]),fun e => y (by rw [e])⟩
      have left := away _ (C.untouched_away (stay _ hg mem) hp)
      exact ⟨left.1,left.2,away _ (step.away_dormant off)⟩
    intro v a ha
    rcases List.mem_append.mp ha with old | new
    · obtain ⟨g,hg,mem,hp,off⟩ := marks v a old
      have keep := stay _ hg mem
      refine ⟨g,step.untouched_group keep,?_,hp,step.dormant_kept off⟩
      rw [← Finset.image_congr (step.stable_label keep)]
      exact List.mem_append_left _ mem
    obtain ⟨_,hl,_⟩ := C.mem_sites A.A new
    exact ⟨C.fresh,step.fresh_group,List.mem_append_right _ (List.mem_singleton.mpr
      (by rw [step.labels]; rfl)),C.fresh_of_left hl,step.dormant new⟩

theorem Step.tied_independent (first : X.Step T Y r) (middle : Y.Fragment U L R)
    (pos : U.Positive) (last : U.Step S V s) (tail : V.GateStack (fun _ => Finset.univ) Z.cut)
    (start : Z.rowHeight (T.newRow X.B X.A X.c) = H)
    (height : ∀ a ∈ R, Z.rowHeight a = H)
    (stop : Z.rowHeight (S.newRow U.B U.A U.c) = H) :
    T.fresh ∈ S.untouched ∧ ∀ a, ¬S.away a → T.away a := by
  have post := (GateStack.push .start last (fun _ _ _ => Finset.mem_univ _)).append tail
  have lab : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by
    rw [first.labels]
    rfl
  obtain ⟨live,same⟩ := middle.tied_keep post height first.fresh_group (lab.symm ▸ start)
  have stay := last.untouched_of_tie pos tail live (by rw [← same,lab,start,stop])
  refine ⟨stay,?_⟩
  rintro ⟨v,i⟩ used
  by_contra no
  obtain ⟨a,ha,rfl | rfl⟩ := first.site_of_used no
  · obtain ⟨_,hl,_⟩ := T.mem_sites X.A ha
    exact used (S.untouched_away stay (T.fresh_of_left hl))
  exact used (last.away_dormant (middle.gates.dormant (first.dormant ha)))

end TriangleFree.Search.Cut

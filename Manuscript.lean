-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RationalCertificate
public import TriangleFree.StarSystem
public import TriangleFree.DoubleClosest

@[expose] public section

/-!
Theorem 10 with the manuscript's terminal count, followed by both parts of Lemma 31.
The involution fixes the unused slots in the rectangular table.
-/
namespace TriangleFree
open TriangleFree.Dual
variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {F : Table n m ℚ}
  {K : Table n m ℝ} {Z : Assignment n m}

def Dual.Wires.terminalCount (W : Wires n m) : ℕ :=
  (Finset.univ.filter fun p => W.rev p ≠ p).card

namespace Search.Position

/-- Every surviving contraction consumed a live port in the replay. -/
theorem Ordered.row_bound {P X : Position W D K} (h : P.Ordered X) :
    X.H.card ≤ W.terminalCount := by
  obtain ⟨_,_,_,⟨_,hist,_⟩,_⟩ := h
  have bare := hist.projection.bare
  obtain ⟨i,st⟩ := hist.projection.gates.stack
  obtain ⟨le,size⟩ := st.accounting
  rw [bare.empty,Finset.card_empty,zero_add] at size
  have initial : P.cut.L.count = W.terminalCount := by
    unfold Layout.count Wires.terminalCount
    congr 1
    ext p
    simp [Layout.live_iff, Layout.marked, bare.groups, bare.wire]
  exact size.trans_le ((Nat.le_add_left _ _).trans (le.trans_eq initial))

end Search.Position

/-- The valuations are rational. The local distributions in Exact may be real. -/
theorem Search.laminar_real (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z) :
    ∃ (R : Family n m) (A : Assignment n m),
      R.card ≤ W.terminalCount ∧ Dual.Exact W D (liftTable ℝ F) R A := by
  apply exact_restricted (fun R _ => R.card ≤ W.terminalCount)
  intro ε pos
  obtain ⟨d,ind,close,_⟩ := generic_perturbations D F pos
  obtain ⟨P,blank,mid⟩ := Search.Position.initial_position exchange feas ind
  obtain ⟨X,_,_,_,_,A,past,_,_,_,_,_,optimal⟩ :=
    Search.Position.bounded_search feas blank mid
  exact ⟨_,close,X.H,A,past.state.1.2.2.2.row_bound,optimal⟩

/-- The same count for the common rational certificate at every optimum. -/
theorem Dual.terminal_certificate (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z) :
    ∃ (R : Family n m) (C : Certificate W D F R), R.card ≤ W.terminalCount ∧ ValidRows W R ∧
      (∀ r ∈ R, 0 < C.fee r) ∧ (∃ B, Tight C B) ∧
      ∀ B, Feasible W D B → (Tight C B ↔ ∀ U, Feasible W D U → eval U F ≤ eval B F) := by
  obtain ⟨H,Y,size,realExact⟩ := Search.laminar_real exchange feas
  have dual := realExact.rational
  obtain ⟨T,sub,_,_,cert⟩ := dual.rates
  obtain ⟨S,inc,C,pos,tight⟩ := cert.restrict
  have keep := inc.trans sub
  have valid : ValidRows W S :=
    ⟨fun _ hr _ hx _ hs _ hy => dual.1.1 _ (keep hr) _ hx _ (keep hs) _ hy,
      fun _ hr => dual.1.2 _ (keep hr)⟩
  refine ⟨S,C,(Finset.card_le_card keep).trans size,valid,pos,⟨Y,tight⟩,fun B good => ⟨?_,?_⟩⟩
  · exact fun best _ ok => (tight_bound valid best).optimal ok
  intro best
  exact C.tight_of_value valid pos good
    ((le_antisymm (dual.optimal good) (best Y dual.2.1)).trans (tight_value tight))

end TriangleFree

namespace TriangleFree.Graph
open Query DoubleWord
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {B : DoubleWord n m}

/-- Lemma 31. Every nearest extension of the specified endpoint works. -/
theorem nearest_extension (hi : Indecomposable G.family M N) (_hb : B ∈ G.doubleFamily)
    (proj : first B = N)
    (least : ∀ C ∈ G.doubleFamily, first C = N → dist (G.double M) B ≤ dist (G.double M) C) :
    Indecomposable G.doubleFamily (G.double M) B := by
  intro C hc D hd sp
  have split : Split M N (first C) (first D) := by
    rw [← proj]
    have orig : Split (first (G.double M)) (first B) (first C) (first D) :=
      fun i => sp (Fin.castAdd (m + (n+n)) i)
    rwa [first_double] at orig
  have size := split_dist sp
  have contains : ∀ U ∈ G.doubleFamily, first U ∈ G.family := by
    intro U hu
    exact (G.mem_family _).mpr ((G.mem_doubleFamily _).mp hu).1
  rcases hi _ (contains _ hc) _ (contains _ hd) split with c|d
  · have := least D hd (split.after_left c)
    exact Or.inl ((dist_zero_iff (G.double M) C).mp (by omega)).symm
  · have rev : Split M N (first D) (first C) := by
      intro i
      rw [split i, add_comm]
    have := least C hc (rev.after_left d)
    exact Or.inr ((dist_zero_iff (G.double M) D).mp (by omega)).symm

/-- Lemma 31. The same signs work on all restrictions, with no bound on
the size of the record and no condition that the first copies differ. -/
theorem all_restrictions (hm : G.Feasible M) (hb : G.DoubleFeasible B)
    (hi : Indecomposable G.doubleFamily (G.double M) B) :
    ∃ tags, ∀ s, Reports (G.encodeStar hb tags) s → G.starOK s ∧ G.Screen M s := by
  have rigid := G.rigid_of_double (G.double_feasible hm) hb hi
  rw [first_double] at rigid
  obtain ⟨tags,replay,legal⟩ := G.first_replay hm hb hi
  refine ⟨tags,fun s r => ⟨G.encode_ok hb tags r,?_⟩⟩
  obtain ⟨net,pairs⟩ := G.first_tests hb tags replay r
  exact ⟨legal s r,G.short_encode hm hb rigid tags r,
    G.innerRigid_encode hm hb rigid tags r,G.paired_encode hm hb rigid tags r,
    net,G.zeroOK_encode hb tags replay r,pairs⟩

end TriangleFree.Graph

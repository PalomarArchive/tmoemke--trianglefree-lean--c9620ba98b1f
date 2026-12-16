-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectTriangles

@[expose] public section

/-! Build induced chains one triangle at a time. Reject an extension
as soon as an intersection with an older triangle has the wrong size. -/
namespace TriangleFree.Graph
open Finset Visible
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {k : ℕ}
    {A : Finset (Fin n)} {L : List (Finset (Fin n))}

def fitsChain (A : Finset (Fin n)) : List (Finset (Fin n)) → Bool
  | [] => true
  | B :: l => decide ((A ∩ B).card = 2) && l.all fun C => decide ((A ∩ C).card ≤ 1)

def chainHeads (M N : Word m) (l : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (G.checkTriangles M N).filter fun A => fitsChain A l = true

def chainRounds (ts : Finset (Finset (Fin n))) : ℕ → Finset (List (Finset (Fin n)))
  | 0 => {[]}
  | k+1 => (chainRounds ts k).biUnion fun l =>
      (ts.filter fun A => fitsChain A l = true).image fun A => A :: l

def checkChains (M N : Word m) (k : ℕ) := chainRounds (G.checkTriangles M N) k

theorem checkChains_zero : G.checkChains M N 0 = {[]} := by
  rw [checkChains,chainRounds]

theorem checkChains_succ : G.checkChains M N (k+1) =
    (G.checkChains M N k).biUnion fun l => (G.chainHeads M N l).image fun A => A :: l := by
  rw [checkChains,chainRounds]
  rfl

theorem mem_checkChains :
    A :: L ∈ G.checkChains M N (k+1) ↔
      L ∈ G.checkChains M N k ∧ Tri (G.unionAdj M N) A ∧ fitsChain A L = true := by
  rw [checkChains_succ,mem_biUnion]
  constructor
  · rintro ⟨l,h,ha⟩
    obtain ⟨B,hb,eq⟩ := mem_image.mp ha
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain ⟨tri,fit⟩ := mem_filter.mp hb
    exact ⟨h,G.mem_checkTriangles.mp tri,fit⟩
  rintro ⟨h,tri,fit⟩
  exact ⟨L,h,mem_image.mpr ⟨A,mem_filter.mpr ⟨G.mem_checkTriangles.mpr tri,fit⟩,rfl⟩⟩

theorem length_checkChains (h : L ∈ G.checkChains M N k) : L.length = k := by
  induction k generalizing L with
  | zero =>
    simp only [checkChains_zero,mem_singleton] at h
    rw [h]; rfl
  | succ k ih =>
    rw [checkChains_succ,mem_biUnion] at h
    obtain ⟨l,hl,e⟩ := h
    obtain ⟨A,_,rfl⟩ := mem_image.mp e
    rw [List.length_cons,ih hl]

def chainChunk (k : ℕ) (T : ℕ → Finset (Fin n)) := List.ofFn fun i : Fin k => T i.val

theorem chainChunk_succ (k : ℕ) (T : ℕ → Finset (Fin n)) :
    chainChunk (k+1) T = T 0 :: chainChunk k (fun i => T (i+1)) :=
  List.ofFn_succ

theorem chunk_fit (T : ℕ → Finset (Fin n)) :
    fitsChain A (chainChunk k T) = true ↔
      (0 < k → (A ∩ T 0).card = 2) ∧ ∀ j, 0 < j → j < k → (A ∩ T j).card ≤ 1 := by
  cases k with
  | zero => simp [chainChunk,fitsChain]
  | succ k =>
    rw [chainChunk_succ,fitsChain,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    simp only [chainChunk,List.mem_ofFn,decide_eq_true_eq]
    constructor
    · rintro ⟨next,far⟩
      refine ⟨fun _ => next,?_⟩
      intro j pos lt
      cases j with
      | zero => omega
      | succ j => exact far _ ⟨⟨j,by omega⟩,rfl⟩
    rintro ⟨next,far⟩
    refine ⟨next (by omega),?_⟩
    rintro C ⟨i,rfl⟩
    exact far _ (by omega) (by omega)

theorem chunk_mem (k : ℕ) (T : ℕ → Finset (Fin n)) :
    chainChunk k T ∈ G.checkChains M N k ↔
    (∀ i, i < k → Tri (G.unionAdj M N) (T i)) ∧
    (∀ i, i+1 < k → (T i ∩ T (i+1)).card = 2) ∧
    (∀ i j, i+1 < j → j < k → (T i ∩ T j).card ≤ 1) := by
  induction k generalizing T with
  | zero => simp [chainChunk,checkChains_zero]
  | succ k ih =>
    rw [chainChunk_succ,mem_checkChains,ih,chunk_fit]
    constructor
    · rintro ⟨⟨tri,next,far⟩,first,step,apart⟩
      refine ⟨?_,?_,?_⟩
      · rintro (_|i) hi
        · exact first
        exact tri i (by omega)
      · rintro (_|i) hi
        · exact step (by omega)
        exact next i (by omega)
      rintro (_|i) (_|j) h hj
      · omega
      · exact apart j (by omega) (by omega)
      · omega
      exact far i j (by omega) (by omega)
    rintro ⟨tri,next,far⟩
    exact ⟨⟨fun i hi => tri (i+1) (by omega),fun i hi => next (i+1) (by omega),
      fun i j h hj => far (i+1) (j+1) (by omega) (by omega)⟩,tri 0 (by omega),
      fun hk => next 0 (by omega),fun j hj lt => far 0 (j+1) (by omega) (by omega)⟩

theorem checkChains_empty :
    G.checkChains M N 20 = ∅ ↔ ∀ T, ¬Chain (G.unionAdj M N) T := by
  constructor
  · intro empty T h
    have mem := (G.chunk_mem (M := M) (N := N) 20 T).mpr
      ⟨fun i hi => ⟨h.card i hi,h.clique i hi⟩,h.next,h.far⟩
    exact notMem_empty _ (empty ▸ mem)
  intro stop
  refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
  let T (i : ℕ) := l.getD i ∅
  have eq : chainChunk 20 T = l := by
    rw [← G.length_checkChains hl]
    refine Eq.trans ?_ (List.ofFn_getElem (xs := l))
    unfold chainChunk
    apply congrArg List.ofFn
    funext i
    unfold T
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [← eq,chunk_mem] at hl
  exact stop T ⟨fun i hi => (hl.1 i hi).1,fun i hi => (hl.1 i hi).2,hl.2.1,hl.2.2⟩

end TriangleFree.Graph

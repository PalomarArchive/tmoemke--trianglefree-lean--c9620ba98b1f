-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleSupply

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x z : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {u v : Fin n} {U V : Finset (Fin n)} {W W' : TurnKey n k} {e i j : Fin m}

/-- When a center sees any edge of a visible page it sees the
entire page. Every such reader uses the same component key. -/
def ReadKey (G : Graph n k) (M : Word k) (U V : Finset (Fin n)) (x : Transcript n k)
    (W : TurnKey n k) : Prop :=
  ∃ u ∈ G.centers M (reported x) U V, W ∈ G.views M x u

theorem ReadKey.unique (h : ReadKey G M U V x W) (h' : ReadKey G M U V x W')
    {r : Fin k} (a : r ∈ W.1) (b : r ∈ W'.1) : W = W' := by
  obtain ⟨_,_,p⟩ := h
  obtain ⟨_,_,q⟩ := h'
  exact G.views_unique (G.views_both p a).1 (G.views_both q b).1 a b

variable (same : ∀ i, H.edge i = G.edge (ι i))
    (read : G.Completed M U V x z) (ok : G.Admissible M z) (hW : ReadKey G M U V x W)
include hW

theorem ReadKey.actual (same : ∀ i, H.edge i = G.edge (ι i))
    (vis : ∀ i ∈ K.val, tint (M ∘ ι) (reported x ∘ ι) i = true)
    (hit : i ∈ K.val) (pos : ι i ∈ W.1) : ∀ j ∈ K.val, ι j ∈ W.1 := by
  obtain ⟨_,_,p⟩ := hW
  exact G.mark_view_closed same p K vis ⟨i,hit,pos⟩

theorem ReadKey.pull (h : ∀ i ∈ K.val, tint (M ∘ ι) (reported W.2 ∘ ι) i = true) :
    ∀ i ∈ K.val, tint (M ∘ ι) (reported x ∘ ι) i = true := by
  obtain ⟨_,_,p⟩ := hW
  obtain ⟨A,_,rfl⟩ := mem_image.mp p
  intro i hi
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (h i hi) with old|new
  · exact .inl old
  obtain ⟨u,b,hb,j⟩ := (reported_iff (ι i)).mp new
  exact .inr ((reported_iff (ι i)).mpr ⟨u,b,(mem_filter.mp hb).1,j⟩)

include read

theorem ReadKey.localWord (sub : ∀ i ∈ K.val, ι i ∈ W.1) :
    ∀ i ∈ K.val, tint (M ∘ ι) (reported W.2 ∘ ι) i = true := by
  obtain ⟨_,_,p⟩ := hW
  exact G.mark_view_local read.legal p K sub

theorem ReadKey.eq (hi : ι i ∈ W.1) :
    (reported W.2 ∘ ι) i = (reported x ∘ ι) i := by
  obtain ⟨_,_,p⟩ := hW
  exact G.view_report read.legal p hi

theorem ReadKey.opp (hi : ι i ∈ W.1) (hj : ι j ∈ W.1) :
    Opposite (M ∘ ι) (reported W.2 ∘ ι) i j ↔ Opposite (M ∘ ι) (reported x ∘ ι) i j := by
  rw [Opposite,Opposite,hW.eq read hi,hW.eq read hj]

include ok same

theorem ReadKey.pay (P : Model H β) (T : Finset (Fin n)) (sub : ∀ i ∈ K.val, ι i ∈ W.1) :
    P.wordChoice T (reported W.2 ∘ ι) K = P.wordChoice T (reported x ∘ ι) K := by
  obtain ⟨u,hu,p⟩ := hW
  rw [P.wordChoice_view T same read ok hu p sub,P.wordChoice_chart T same M read.legal]

omit [Fintype β] in
theorem ReadKey.fan (P : Model H β) (T : Finset (Fin n)) (sub : ∀ i ∈ K.val, ι i ∈ W.1)
    (e : Fin m) (hv : v ∈ K.sites) :
    P.fan T (tint (M ∘ ι) (reported W.2 ∘ ι)) e v =
      P.fan T (tint (M ∘ ι) (reported x ∘ ι)) e v := by
  obtain ⟨u,hu,p⟩ := hW
  exact P.mark_view T same read ok hu p sub e hv

end TriangleFree.Forest.Model

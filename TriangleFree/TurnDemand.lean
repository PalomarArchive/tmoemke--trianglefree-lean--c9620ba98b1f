-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnDegree
public import TriangleFree.TurnRule
public import TriangleFree.TurnViewKeys
public import TriangleFree.WireTurnMatrix

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}

noncomputable def answer (s : Transcript n m) (v : Fin n) : Star m :=
  if h : innerQuery s v then Classical.choose h else
    (⟨∅,by simp⟩,⟨∅,by simp⟩,false,false,fun _ => 0)

theorem answer_mem (hv : innerQuery s v) : (v,answer s v) ∈ s := by
  rw [answer,dite_eq_left hv]
  exact Classical.choose_spec hv

theorem answer_eq (coh : Coherent s) (ha : (v,a) ∈ s) : answer s v = a :=
  coh _ _ _ (answer_mem ⟨_,ha⟩) ha

noncomputable def raw (M : Word m) (s : Transcript n m) (v : Fin n) (i : Fin m) : ℤ :=
  G.readSign (G.double M) v (answer s v) false (Fin.castAdd 2 i)

noncomputable def demand (M : Word m) (K : TurnKey n m) (v : Fin n) : ℤ :=
  if innerQuery K.2 v then ∑ i ∈ K.1, G.raw M K.2 v i else 0

theorem report_sector (M : Word m) (R : Fin n → Fin n → Prop) (A : Finset (Fin n))
    (v : Fin n) (a : Star m) :
    G.reportNet M R A v a =
      ∑ i ∈ G.sector R A, G.readSign (G.double M) v a false (Fin.castAdd 2 i) := by
  rw [reportNet,sum_filter,Fin.sum_univ_add,sector,sum_filter]
  simp only [linkAt,Fin.append_left,Fin.append_right,block_mem,block_slack,↓reduceIte,
    true_and,sum_const_zero,add_zero]

theorem view_answer (coh : Coherent x) (A : Finset (Fin n))
    (inside : v ∈ component (G.unionAdj M (reported x)) A) (hv : innerQuery x v) :
    answer (G.excerpt M A x) v = answer x v := by
  apply coh v
  · have mem : innerQuery (G.excerpt M A x) v :=
      ⟨_,mem_filter.mpr ⟨answer_mem hv,inside⟩⟩
    exact (mem_filter.mp (answer_mem mem)).1
  exact answer_mem hv

theorem view_demand (coh : Coherent x) {A : Finset (Fin n)}
    (inside : v ∈ component (G.unionAdj M (reported x)) A) (hv : innerQuery x v) :
    G.demand M (G.view M A x) v =
      G.reportNet M (G.unionAdj M (reported x)) A v (answer x v) := by
  rw [report_sector]
  have mem : innerQuery (G.excerpt M A x) v := ⟨_,mem_filter.mpr ⟨answer_mem hv,inside⟩⟩
  simp only [demand,view,mem,↓reduceIte,raw,G.view_answer coh A inside hv]

end TriangleFree.Graph

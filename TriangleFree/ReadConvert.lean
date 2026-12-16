-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadPlan

@[expose] public section

namespace TriangleFree.Graph.ChartPlan
open Query Query.Probe Finset TriangleFree.Dual
open scoped Classical
variable {n m k g r : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}
    {L : Law (Fin n) (Star m) k} {D : G.ChartPlan M w g r}
    (ok : D.Consistent) (hm : G.Feasible M)
    (sound : Sound (G.starSpec (G.Screen M)) L) (hk : 3391 ≤ k)

include sound hk in
theorem admissible {z : Transcript n m} (size : z.card ≤ 2260) (pos : 0 < L.mass z) :
    G.Admissible M z :=
  ⟨size,L.coherent_positive (by omega) pos,(sound _ (by omega) pos).1,
    G.report_ok sound (by omega) pos,(sound _ (by omega) pos).2⟩

include hm sound hk in
theorem sees_of_reports {i : Fin g} {x z : Transcript n m} (size : z.card ≤ 2260)
    (pos : 0 < L.mass z) (r : (G.chart M (D.B i) (D.C i) 1130).Reports x z) :
    D.Sees i x z := by
  have := D.bd i
  exact G.chart_complete hm sound (by omega) pos (by omega) r

include ok hm sound hk

noncomputable def Consistent.readers : Readers D.W L 1130 (Fin g) (Transcript n m) where
  tree i := G.chart M (D.B i) (D.C i) 1130
  depth _ := G.chart_depth ..
  see := D.see
  signal := D.signal
  reader := D.reader
  part := D.part
  agree z sz pos p c seen x y a b := ok.agree z (admissible sound hk sz pos) p c seen x y
    (sees_of_reports hm sound hk sz pos a) (sees_of_reports hm sound hk sz pos b)
  paired z sz pos p x y a b := ok.paired z (admissible sound hk sz pos) p x y
    (sees_of_reports hm sound hk sz pos a) (sees_of_reports hm sound hk sz pos b)
  split z sz pos v i x a := ok.split z (admissible sound hk sz pos) v i x
    (sees_of_reports hm sound hk sz pos a)
  cancel z sz pos v i j x y a b := ok.cancel z (admissible sound hk sz pos) v i j x y
    (sees_of_reports hm sound hk sz pos a) (sees_of_reports hm sound hk sz pos b)

noncomputable def price (D : G.ChartPlan M w g r) (L : Law (Fin n) (Star m) k) (v : Fin g) : ℚ :=
  (G.chart M (D.B v) (D.C v) 1130).act (D.credit v) L.mass ∅

theorem Consistent.total_bound :
    dot w (gain (G.starSpec (G.Screen M)) M L.mass) ≤ ∑ v, D.price L v :=
  G.chart_pays hm sound hk D.B D.C D.bd D.coeff D.total D.cover D.credit D.transfer
    (fun z sz pos i x c => ok.pay i x ⟨z,admissible sound hk sz pos,c⟩)
    (fun z sz pos => ok.reverse z (admissible sound hk sz pos))

variable (budget : 3*1130 < k)
theorem Consistent.price_eq (v : Fin g) :
    D.price L v = ∑ x, ((ok.readers hm sound hk).observe budget).mass v x * D.credit v x :=
  act_split _ _ _ _

theorem Consistent.valid {v : Fin g} {x : Transcript n m}
    (pos : 0 < ((ok.readers hm sound hk).observe budget).mass v x) : D.Valid v x := by
  obtain ⟨z,sz,p,r⟩ := (ok.readers hm sound hk).outcome budget pos
  exact ⟨z,admissible sound hk (by omega) p,sees_of_reports hm sound hk (by omega) p r⟩

end TriangleFree.Graph.ChartPlan

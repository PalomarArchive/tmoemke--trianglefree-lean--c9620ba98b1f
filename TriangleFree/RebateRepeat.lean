-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustHard
public import TriangleFree.AdjustWeights

@[expose] public section

/-! When a repeated terminal at the central endpoint splits, two completed
pages avoid the other endpoint and cannot coincide. Their gains therefore
leave enough of the shared edge budget to cover the full rebate. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k : Fin n} {U : Finset (Fin n)} {d e : Fin m}
    {x y : Word m × β} {K L : G.Page}

theorem Tip.repeat_charge (t : P.Tip U k a e) (l : P.Laws) (ev : P.EvenExchange)
    (ba : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (hb : b ∈ U) (kb : k ≠ b) (hx : P.Valid (holes U a k) x) (hy : P.Valid (holes U a k) y)
    (hit : P.Hit x e K) (alt : P.Hit y e L)
    (disj : ∀ s, G.incidence k s = 1 → bit (x.1 s) + bit (y.1 s) ≤ 1) :
    P.gain K + P.gain L + P.rebate a b ≤ P.q e := by
  obtain ⟨u,f,g,hf,hg,eq,xf,_⟩ := t.link.at_put K (hx.1 K hit.1) hit.2.2
  obtain ⟨v,i,j,hi,hj,eq',_⟩ := t.link.at_put L (hy.1 L alt.1) alt.2.2
  have ne : K ≠ L := by
    rintro rfl
    have yf := alt.2.2 f (by simp [eq])
    rw [put_of_ne (hf.apart t.link hg.ne.symm)] at yf
    specialize disj f (by simp [hf.incidence])
    norm_num [xf,yf,bit] at disj
  have H : Frame K u a k e f g := ⟨t.link.symm,hf.symm,hg.symm,eq⟩
  have J : Frame L v a k e i j := ⟨t.link.symm,hi.symm,hj.symm,eq'⟩
  have out : G.incidence b e ≠ 1 := by simp [t.link.incidence,kb.symm,ba.ne]
  have delb : holes U a k b = 2 := by norm_num [holes,del,slot,hb,ba.ne,kb.symm]
  exact first_charge H J l ev hit.1 alt.1 ne ba strong pos kb.symm
    (fun h => hit.avoids_deleted out hx delb (H.touch.mpr (.inl h)))
    (fun h => alt.avoids_deleted out hy delb (J.touch.mpr (.inl h)))

end TriangleFree.Forest.Model

-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkRead

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {k : ℕ} {H : Graph n k} {ι : Fin m → Fin k} {B : Word k}
    {r s z : Transcript n k} {U V W : Finset (Fin n)} {c : Fin m}
    {q : ↥(P.treeEdges T)}

variable (R : H.TurnRule B) (same : ∀ i, G.edge i = H.edge (ι i)) (ok : H.Admissible B z)
    (read : H.Completed B (P.bookSites T (.inl q)) V r z)
    (pair : q.val = e ∨ q.val = f)
include same ok read pair

theorem red_read :
    P.RedSend T (B ∘ ι) (reported r ∘ ι) (tipAgree ι R r) e f K ↔
      P.RedSend T (B ∘ ι) (reported z ∘ ι) (tipAgree ι R z) e f K := by
  constructor
  · rintro ⟨hk,he,hf,miss,off,old,gone,w,u,v,c,D,sel,big,j⟩
    obtain ⟨se,sf,sc,fan,h⟩ := dark_read same ok read D pair
    have eq := R.signs_same read ok (h (.inl sel))
    refine ⟨hk,he,hf,miss,se.symm.trans off,old,sf.symm.trans gone,w,u,v,c,D,sel,?_,?_⟩
    · rwa [← fan]
    simpa only [tipAgree,sc,eq] using j
  rintro ⟨hk,he,hf,miss,off,old,gone,w,u,v,c,D,sel,big,j⟩
  obtain ⟨se,sf,sc,fan,h⟩ := dark_read same ok read D pair
  have eq := R.signs_same read ok (h (.inl sel))
  refine ⟨hk,he,hf,miss,se.trans off,old,sf.trans gone,w,u,v,c,D,sel,?_,?_⟩
  · rwa [fan]
  simpa only [tipAgree,sc,eq] using j

theorem blue_read :
    P.BlueSend T (B ∘ ι) (reported r ∘ ι) (tipAgree ι R r) e f K ↔
      P.BlueSend T (B ∘ ι) (reported z ∘ ι) (tipAgree ι R z) e f K := by
  constructor
  · rintro ⟨hk,he,hf,miss,off,old,on,wet,w,u,v,c,D,cold,sel,j⟩
    obtain ⟨se,sf,sc,_,h⟩ := dark_read same ok read D pair
    have eq := R.signs_same read ok (h (.inr sel))
    refine ⟨hk,he,hf,miss,se.symm.trans off,old,sf.symm.trans on,wet,w,u,v,c,D,cold,
      sc.symm.trans sel,?_⟩
    simpa only [tipAgree,eq] using j
  rintro ⟨hk,he,hf,miss,off,old,on,wet,w,u,v,c,D,cold,sel,j⟩
  obtain ⟨se,sf,sc,_,h⟩ := dark_read same ok read D pair
  have eq := R.signs_same read ok (h (.inr (sc.trans sel)))
  refine ⟨hk,he,hf,miss,se.trans off,old,sf.trans on,wet,w,u,v,c,D,cold,sc.trans sel,?_⟩
  simpa only [tipAgree,eq] using j

end TriangleFree.Forest.Model

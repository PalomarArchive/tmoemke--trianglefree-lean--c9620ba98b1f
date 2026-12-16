-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {e : Fin m} {K : G.Page}
    {M N N' : Word m} {pay pay' : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop}

theorem Needs.congr (h : P.Needs T M N pay e K)
    (eq : ∀ K, P.Sight T M N K → N (P.chordOf T K) = true → pay K = pay' K) :
    P.Needs T M N pay' e K := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.imp_left ?_⟩
  rintro ⟨old,new,on,select⟩
  exact ⟨old,new,on,(eq K h.1 on).symm.trans select⟩

/-- Assignments on invisible or deleted chords can be adjusted
without changing any of the prescribed turns. -/
theorem BookTurns.congr (h : P.BookTurns T M N pay J)
    (eq : ∀ K, P.Sight T M N K → N (P.chordOf T K) = true → pay K = pay' K) :
    P.BookTurns T M N pay' J := by
  have back := fun K hk on => (eq K hk on).symm
  constructor
  · exact h.opp
  · intro e he free
    exact h.leaf he (fun ⟨K,b⟩ => free ⟨K,b.congr eq⟩)
  · intro e K want
    obtain ⟨L,hL,pair⟩ := h.hook ⟨want.1.congr back,want.2⟩
    exact ⟨L,⟨hL.1.congr eq,hL.2⟩,pair⟩
  intro K w u v c e f H hf need
  exact h.center H hf (need.congr back)

theorem Sight.change (h : P.Sight T M N K)
    (eq : ∀ i ∈ K.val, N i = N' i) : P.Sight T M N' K := by
  have vis (i) (hi : i ∈ K.val) : tint M N' i = true := by
    rw [tint,← eq i hi]
    exact h.2 i hi
  obtain ⟨mem,w,u,v,c,e,f,H,he,hf,_⟩ := mem_chords.mp h.1
  exact ⟨mem_chords.mpr ⟨mem,w,u,v,c,e,f,H,he,hf,vis c H.mem⟩,vis⟩

theorem Needs.change (h : P.Needs T M N pay e K) (l : P.Laws)
    (eq : ∀ i ∈ K.val, N i = N' i) (matchPay : pay K = pay' K) :
    P.Needs T M N' pay' e K := by
  refine ⟨h.1.change eq,h.2.1,h.2.2.1,?_⟩
  rw [← eq _ h.2.2.1,← eq _ (h.1.ch l).mem,← matchPay]
  exact h.2.2.2

theorem Wants.change (h : P.Wants T M N pay e K) (l : P.Laws)
    (eq : ∀ i ∈ K.val, N i = N' i) (matchPay : pay K = pay' K) :
    P.Wants T M N' pay' e K := by
  refine ⟨h.1.change l eq matchPay,?_⟩
  rw [← eq _ (h.1.1.ch l).mem]
  exact h.2

end TriangleFree.Forest.Model

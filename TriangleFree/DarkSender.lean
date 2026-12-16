-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkChart
public import TriangleFree.MarkCap

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

abbrev TipTest (n m : ℕ) := Fin n → Fin m → Fin m → Prop

/-- At a missing edge e, send an old charge to f on a common chord
or on two tips of equal sign. The mark is on the union of both fans. -/
def RedSend (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (agree : TipTest n m)
    (e f : Fin m) (K : G.Page) : Prop :=
  K ∈ P.T ∧ e ∈ P.treeEdges T ∧ f ∈ P.treeEdges T ∧ M e = false ∧ N e = false ∧
  M f = true ∧ N f = false ∧ ∃ w u v c, Frame K w u v c e f ∧ M c = true ∧
    2 ≤ (P.fan T (tint M N) e w).card ∧ (N c = true ∨ agree u c f)

/-- At a nonempty missing edge send a newly inserted charge to f
when the two blue tips have equal signs. -/
def BlueSend (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (agree : TipTest n m)
    (e f : Fin m) (K : G.Page) : Prop :=
  K ∈ P.T ∧ e ∈ P.treeEdges T ∧ f ∈ P.treeEdges T ∧ M e = false ∧ N e = false ∧
  M f = false ∧ N f = true ∧ ¬ P.Dry T M e ∧ ∃ w u v c, Frame K w u v c e f ∧
    M c = false ∧ N c = true ∧ agree u c f

noncomputable def exports (P : Model G β) (send : Fin m → Fin m → G.Page → Prop)
    (e : Fin m) : Finset G.Page :=
  P.T.filter (fun K => ∃ f, send e f K)

noncomputable def imports (P : Model G β) (send : Fin m → Fin m → G.Page → Prop)
    (e : Fin m) : Finset G.Page :=
  P.T.filter (fun K => ∃ f, send f e K)

/-- The partner causing loss of an old charge, determined before
selecting any hybrid. -/
noncomputable def coedge (P : Model G β) (T : Finset (Fin n)) (e : Fin m)
    (K : G.Page) : Fin m :=
  pickFree (fun f => f ∈ P.treeEdges T ∧ f ∈ K.val ∧ f ≠ e) e

variable {c : Fin m} {agree : TipTest n m}

theorem Frame.coedge (H : Frame K w u v c e f) (l : P.Laws) (he : e ∈ P.treeEdges T)
    (hf : f ∈ P.treeEdges T) : P.coedge T e K = f := by
  have ch : P.ChordAt T K c := ⟨_,_,_,_,_,H,he,hf⟩
  have ex : ∃ r, r ∈ P.treeEdges T ∧ r ∈ K.val ∧ r ≠ e :=
    ⟨f,hf,H.turn.mem,H.H.apart H.F H.E.ne⟩
  rw [Model.coedge,pickFree,dite_eq_left ex]
  have hit := ex.choose_spec.1
  have mem := ex.choose_spec.2.1
  have ne := ex.choose_spec.2.2
  have neq : ex.choose ≠ c := fun eq => ch.not_tree l (eq ▸ hit)
  generalize ex.choose = j at mem ne neq ⊢
  simp only [H.eq,mem_insert,mem_singleton] at mem
  exact (mem.resolve_left neq).resolve_left ne

theorem RedSend.routed (h : P.RedSend T M N agree e f K) :
    K ∈ P.routed T M f ∧ K ∈ P.routed T M e := by
  obtain ⟨hk,he,hf,_,_,_,_,w,u,v,c,H,old,_⟩ := h
  have ch := mem_chords.mpr ⟨hk,w,u,v,c,e,f,H,he,hf,old⟩
  exact ⟨mem_routed.mpr ⟨ch,H.turn.mem⟩,mem_routed.mpr ⟨ch,H.swap.mem⟩⟩

theorem BlueSend.routed (h : P.BlueSend T M N agree e f K) :
    K ∈ P.routed T N f ∧ K ∈ P.routed T N e := by
  obtain ⟨hk,he,hf,_,_,_,_,_,w,u,v,c,H,_,new,_⟩ := h
  have ch := mem_chords.mpr ⟨hk,w,u,v,c,e,f,H,he,hf,new⟩
  exact ⟨mem_routed.mpr ⟨ch,H.turn.mem⟩,mem_routed.mpr ⟨ch,H.swap.mem⟩⟩

theorem HubPlan.blue_dry (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (send : P.BlueSend T x.1 N agree e f K) : P.Dry T x.1 f := by
  obtain ⟨hk,he,hf,off,_,_,_,wet,w,u,v,c,H,cold,_⟩ := send
  exact (R.other_dry l ev he hx px H hk hf off cold wet).2

end TriangleFree.Forest.Model

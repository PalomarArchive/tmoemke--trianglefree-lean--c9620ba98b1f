-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyPick
public import TriangleFree.OccupyGroup
public import TriangleFree.OccupyDecode
public import TriangleFree.OccupyTable

@[expose] public section

/-! Reservation exchange for every prescribed family and arbitrary
signed weights in the presence of a valuated binary occupancy table.
The same location may occur any number of times in the table. -/
namespace TriangleFree.Forest
open Finset Graph
variable {n m l : ℕ} {β : Type} {G : Graph n m} {P : Model G β}

theorem Model.encoded_jump (P : Model G β) (p : Tag.Encoding P.O l) : P.Jump := by
  apply P.jump_of_step
  intro i r s x y hr hs lt hx hy
  obtain ⟨X,hX,u,px⟩ := p.read x.2
  obtain ⟨Y,hY,v,py⟩ := p.read y.2
  obtain ⟨ι,fi,d,t,c,h,o⟩ := Tag.Encoding.columns (P := P) p hr hs hx hy hX hY u v px py
  obtain ⟨κ,fk,e,tag,b,g,dec⟩ := Tag.group h o
  exact g.pick dec p.exchange hX hY lt

theorem Model.encoded_exchange (P : Model G β) (p : Tag.Encoding P.O l) :
    P.Exchange ∧ P.EvenExchange := by
  have move : P.Jump := P.encoded_jump p
  exact ⟨move.exchange,move.evenExchange⟩

theorem Tag.table_exchange (T : Finset G.Page) (w : Vec m)
    (S : Finset (Word l)) (F : Word l → ℚ) (f : Fin l → Fin n)
    (z : (fun _ => false : Word l) ∈ S) (h : F (fun _ => false) = 0)
    (ex : Exchange S F) :
    let Q := Model.mk (table S F f z h) T w
    Q.Jump ∧ Q.Exchange ∧ Q.EvenExchange := by
  have move : (Model.mk (table S F f z h) T w).Jump := (Model.mk (table S F f z h) T w).encoded_jump (table_encoding S F f z h ex)
  exact ⟨move,move.exchange,move.evenExchange⟩

end TriangleFree.Forest

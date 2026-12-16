-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBase

@[expose] public section

namespace TriangleFree.Forest.Tag
open Graph
variable {n : ℕ} {β γ : Type}

/-- Independent occupancies share vertex capacity and add their scores. -/
def stack (O : Occupancy n β) (R : Occupancy n γ) : Occupancy n (β × γ) where
  load u := O.load u.1 + R.load u.2
  score u := O.score u.1 + R.score u.2
  nonneg u v := add_nonneg (O.nonneg u.1 v) (R.nonneg u.2 v)
  empty := by
    obtain ⟨b,hb,eb⟩ := O.empty
    obtain ⟨c,hc,ec⟩ := R.empty
    exact ⟨(b,c),fun v => by simp [hb,hc],by simp [eb,ec]⟩

/-- The empty occupancy requires no bits. -/
def blank (n : ℕ) : Encoding (vacuous n) 0 where
  loc := Fin.elim0
  S := {fun _ => false}
  F _ := 0
  exchange _ _ _ _ i := Fin.elim0 i
  even X _ := ⟨0,by simp [load]⟩
  read _ := ⟨fun _ => false,by simp,by funext v; simp [vacuous,load],le_rfl⟩
  write X _ := ⟨(),by funext v; simp [vacuous,load],le_rfl⟩

end TriangleFree.Forest.Tag

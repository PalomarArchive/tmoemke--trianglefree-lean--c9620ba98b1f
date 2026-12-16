-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBase

@[expose] public section

/-!
Congruence of static cuts. The visible domain and all stored values on
it are determined by the projected bits and the frozen original score.
An arbitrary value assigned outside the domain carries no information.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K}

structure Equivalent (X Y : Cut W D K) : Prop where
  layout : X.L = Y.L
  rows : X.H = Y.H
  sites : X.B.f = Y.B.f
  labels : X.B.frame.lab = Y.B.frame.lab
  raw : ∀ v U, priced K X.H X.B.π X.B.fee v U = priced K Y.H Y.B.π Y.B.fee v U
  fees : ∀ a ∈ X.H, X.B.fee a = Y.B.fee a

namespace Equivalent

theorem refl (X : Cut W D K) : X.Equivalent X :=
  ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

variable (h : X.Equivalent Y)
include h

theorem symm : Y.Equivalent X :=
  ⟨h.layout.symm,h.rows.symm,h.sites.symm,h.labels.symm,fun v U => (h.raw v U).symm,
    fun a ha => (h.fees a (h.rows.symm ▸ ha)).symm⟩

theorem trans (g : Y.Equivalent Z) : X.Equivalent Z :=
  ⟨h.layout.trans g.layout,h.rows.trans g.rows,h.sites.trans g.sites,h.labels.trans g.labels,
    fun v U => (h.raw v U).trans (g.raw v U),fun a ha => (h.fees a ha).trans (g.fees a (h.rows ▸ ha))⟩

theorem domain : X.S = Y.S := by
  funext v
  rw [X.B.dom,Y.B.dom,h.sites]

theorem score (v) (U) (hu : U ∈ X.S v) : X.G v U = Y.G v U := by
  have left := X.B.fiber v
  rw [show priced K X.H X.B.π X.B.fee v = priced K Y.H Y.B.π Y.B.fee v from funext (h.raw v)] at left
  rw [X.B.dom] at hu
  exact left.unique (Y.B.fiber v) (fun _ _ => by rw [h.sites]) U hu

theorem paid (price : X.p = Y.p) : X.paid = Y.paid := by
  funext v U
  rw [Cut.paid,Cut.paid,X.payment.full,Y.payment.full,h.raw,price,h.sites]

theorem payment (price : X.p = Y.p) (a) (ha : a ∈ X.H) : X.payment.fee a = Y.payment.fee a := by
  by_cases live : ∃ g ∈ X.L.groups, g.image X.B.frame.lab = a
  · obtain ⟨g,hg,rfl⟩ := live
    obtain ⟨p,hp⟩ := X.L.present _ hg
    rw [X.payment.live _ hg _ hp,h.labels,Y.payment.live _ (h.layout ▸ hg) _ hp,price]
  have off : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a := fun g hg e => live ⟨g,hg,e⟩
  have away : ∀ g ∈ Y.L.groups, g.image Y.B.frame.lab ≠ a := by
    rw [← h.labels,← h.layout]
    exact off
  rw [X.payment.fixed _ ha off,Y.payment.fixed _ (h.rows ▸ ha) away,h.fees _ ha]

theorem refresh {p A c} (act : Light X.L X.S X.G p A c) : (X.refresh act).Equivalent Y :=
  ⟨h.layout,h.rows,h.sites,h.labels,h.raw,h.fees⟩

theorem refresh_right {p A c} (act : Light Y.L Y.S Y.G p A c) : X.Equivalent (Y.refresh act) :=
  ⟨h.layout,h.rows,h.sites,h.labels,h.raw,h.fees⟩

end Equivalent
end TriangleFree.Search.Cut

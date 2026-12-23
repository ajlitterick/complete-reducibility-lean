/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.SubgroupClass

/-!
# Connected subgroups and finite sets of cosets

* `le_of_finite_cosets`: a connected closed subgroup covered by finitely many cosets of a closed subgroup `W` lies
  in `W`.
* `mul_comm_of_finite_normal`: a finite normal subgroup of a connected group is central.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- A connected closed subgroup `Y` covered by finitely many cosets of a closed subgroup `W`
lies in `W`. -/
lemma le_of_finite_cosets {Y W : Subgroup (WithConv (A →ₐ[k] k))} (hY : IsConnectedClosedPoints Y)
    (hW : IsZariskiClosedPoints W) (F : Finset (WithConv (A →ₐ[k] k)))
    (hF : ∀ y ∈ Y, ∃ h ∈ F, h⁻¹ * y ∈ W) : Y ≤ W := by
  have hprime := hY.2
  obtain ⟨h, hh⟩ : ∃ h : WithConv (A →ₐ[k] k), ∀ y ∈ Y, h⁻¹ * y ∈ W := by
    by_contra hcon
    push Not at hcon
    have hq : ∀ h : WithConv (A →ₐ[k] k), ∃ a ∈ vanishingIdeal k A W,
        leftTransAlgHom h⁻¹ a ∉ vanishingIdeal k A Y := by
      intro h
      obtain ⟨y, hy, hyW⟩ := hcon h
      by_contra hall
      push Not at hall
      refine hyW (hW _ fun a ha => ?_)
      have h1 := (mem_vanishingIdeal_iff _ _ _ _).1 (hall a ha) y hy
      rwa [← AlgHom.comp_apply, comp_leftTransAlgHom] at h1
    choose a ha hna using hq
    have hprod : ∏ h ∈ F, leftTransAlgHom h⁻¹ (a h) ∈ vanishingIdeal k A Y := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      obtain ⟨h, hhF, hhy⟩ := hF y hy
      rw [map_prod]
      apply Finset.prod_eq_zero hhF
      rw [← AlgHom.comp_apply, comp_leftTransAlgHom]
      exact (mem_vanishingIdeal_iff _ _ _ _).1 (ha h) _ hhy
    obtain ⟨h, -, hh⟩ := (Ideal.IsPrime.prod_mem_iff).1 hprod
    exact hna h hh
  intro y hy
  have h1 := hh 1 Y.one_mem
  rw [mul_one] at h1
  exact (Subgroup.mul_mem_cancel_left W h1).1 (hh y hy)

/-- A finite normal subgroup of the points of a connected group is central. -/
lemma mul_comm_of_finite_normal [Algebra.FiniteType k A] [IsDomain A]
    (N : Subgroup (WithConv (A →ₐ[k] k))) [N.Normal] (hN : (N : Set (WithConv (A →ₐ[k] k))).Finite)
    {z : WithConv (A →ₐ[k] k)} (hz : z ∈ N) (g : WithConv (A →ₐ[k] k)) : z * g = g * z := by
  classical
  let W : Subgroup (WithConv (A →ₐ[k] k)) := Subgroup.centralizer {z}
  have hWmem : ∀ x, x ∈ W ↔ z * x = x * z := fun x => by
    rw [Subgroup.mem_centralizer_iff]; simp
  have hWc : IsZariskiClosedPoints W := by
    intro x hx
    rw [hWmem]
    have h1 : z * x * z⁻¹ = x := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [← ofConv_conjAlgEquiv_apply, ← sub_eq_zero, ← map_sub]
      refine hx _ ((mem_vanishingIdeal_iff _ _ _ _).2 fun w hw => ?_)
      rw [map_sub, ofConv_conjAlgEquiv_apply, (hWmem w).1 hw, mul_inv_cancel_right, sub_self]
    calc z * x = (z * x * z⁻¹) * z := by group
      _ = x * z := by rw [h1]
  have htop : IsConnectedClosedPoints (⊤ : Subgroup (WithConv (A →ₐ[k] k))) := by
    refine ⟨fun _ _ => Subgroup.mem_top _, ?_⟩
    have : vanishingIdeal k A (⊤ : Subgroup (WithConv (A →ₐ[k] k))) = ⊥ := by
      refine eq_bot_iff.2 fun a ha => ?_
      have hbot : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
      have : IsDomain (A ⧸ (⊥ : Ideal A)) := Ideal.Quotient.isDomain _
      exact mem_of_forall_killsIdeal (k := k) ⊥ fun x _ =>
        (mem_vanishingIdeal_iff _ _ _ _).1 ha x (Subgroup.mem_top _)
    rw [this]; exact Ideal.isPrime_bot
  let F' : Set N := Set.range fun x : WithConv (A →ₐ[k] k) =>
    (⟨x * z * x⁻¹, Subgroup.Normal.conj_mem z hz x⟩ : N)
  have : Finite N := hN
  have hF' : F'.Finite := Set.toFinite _
  let r : N → WithConv (A →ₐ[k] k) := fun y =>
    if h : ∃ x : WithConv (A →ₐ[k] k), x * z * x⁻¹ = y.1 then h.choose else 1
  have hle := le_of_finite_cosets htop hWc (hF'.toFinset.image r) (fun y _ => by
    have hex : ∃ x : WithConv (A →ₐ[k] k), x * z * x⁻¹ = y * z * y⁻¹ := ⟨y, rfl⟩
    refine ⟨r ⟨y * z * y⁻¹, Subgroup.Normal.conj_mem z hz y⟩,
      Finset.mem_image_of_mem _ (hF'.mem_toFinset.2 ⟨y, rfl⟩), ?_⟩
    have hr : r ⟨y * z * y⁻¹, Subgroup.Normal.conj_mem z hz y⟩ = hex.choose :=
      dite_eq_left hex
    rw [hr, hWmem]
    have h2 := hex.choose_spec
    set x := hex.choose
    calc z * (x⁻¹ * y) = x⁻¹ * (x * z * x⁻¹) * y := by group
      _ = x⁻¹ * (y * z * y⁻¹) * y := by rw [h2]
      _ = x⁻¹ * y * z := by group)
  exact (hWmem g).1 (hle (Subgroup.mem_top g))

end GroupScheme
end AlgebraicGeometry

/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.GroundSubgroup
import AlgGroups.Structure.Rationality.Cocharacters
import AlgGroups.Structure.Radical.UnipotentRadicalRelative

/-! # Intersecting a rational subgroup with a parabolic or Levi

A sum of two ideals defined over the ground field descends. To conclude
rationality of the intersection of point subgroups, we must also control
reducedness. Restrict the cocharacter to the reduced subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section General

variable [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
  (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)

include hc in
theorem isReduced_sup_parabolic :
    _root_.IsReduced (A ⧸ (I ⊔ dynamicParabolicIdeal k A c)) := by
  rw [sup_comm, ← comap_map_mk_eq_sup, map_mk_dynamicParabolicIdeal I c hc]
  exact isReduced_quotient_comap_dynamicParabolicIdeal I c hc

include hc in
theorem isReduced_sup_levi :
    _root_.IsReduced (A ⧸ (I ⊔ dynamicLeviIdeal k A c)) := by
  rw [sup_comm, ← comap_map_mk_eq_sup, map_mk_dynamicLeviIdeal I c hc]
  let J := dynamicLeviIdeal k (A ⧸ I) (cocharRestrict I c hc)
  have : _root_.IsReduced ((A ⧸ I) ⧸ J) := isReduced_dynamicLevi _
  obtain ⟨_, e, -⟩ := comap_mk_hopfIdeal_properties (k := k) I J
  exact isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective

end General

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]
  {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))} {H P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsDefinedOver.inf_of_reduced (hH : IsDefinedOver F H)
    (I : Ideal A₀) (J : Ideal (k ⊗[F] A₀)) (he : J = extendIdeal F k I)
    (hp : ∀ g : WithConv ((k ⊗[F] A₀) →ₐ[k] k), KillsIdeal k (k ⊗[F] A₀) J g ↔ Spec.mapMulEquiv g ∈ P)
    (hr : _root_.IsReduced ((k ⊗[F] A₀) ⧸ (vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H) ⊔ J))) :
    IsDefinedOver F (H ⊓ P) := by
  obtain ⟨hH, L, hL⟩ := hH
  unfold extendIdeal at he
  apply isDefinedOver_of_isReduced (L ⊔ I)
  · intro g
    rw [Ideal.map_sup, ← hL, ← he, CommutingCocharacters.killsIdeal_sup_iff, Subgroup.mem_inf, hp]
    exact and_congr ⟨fun hg a ha => ha g hg, hH g⟩ Iff.rfl
  · rw [Ideal.map_sup, ← hL, ← he]
    exact hr

theorem IsDefinedOver.inf_parabolic (hH : IsDefinedOver F H) (h : RationalCochar F c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H) :
    IsDefinedOver F (H ⊓ dynamicParabolic k (k ⊗[F] A₀) c) := by
  obtain ⟨c₀, rfl⟩ := h
  refine hH.inf_of_reduced _ _ (dynamicParabolicIdeal_cocharExt k c₀)
    (killsIdeal_parabolic_iff_mem _) ?_
  apply isReduced_sup_parabolic
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  exact fun t a ha => ha _ (hc t)

theorem IsDefinedOver.inf_levi (hH : IsDefinedOver F H) (h : RationalCochar F c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H) :
    IsDefinedOver F (H ⊓ dynamicLevi k (k ⊗[F] A₀) c) := by
  obtain ⟨c₀, rfl⟩ := h
  refine hH.inf_of_reduced _ _ (dynamicLeviIdeal_cocharExt k c₀)
    (killsIdeal_levi_iff_mem _) ?_
  apply isReduced_sup_levi
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  exact fun t a ha => ha _ (hc t)

end AlgebraicGeometry.GroupScheme

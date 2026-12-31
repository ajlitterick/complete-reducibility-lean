/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Filtration
import AlgGroups.Structure.Rationality.GroundSubgroup

/-! # Descent inside a prescribed subgroup

A cocharacter of an F-defined closed subgroup J has a rational
conjugate under J ∩ U whenever its *ambient* filtration is rational.
We use the reduced subgroup of geometric points of J.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

variable {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))} {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem cocharExt_push_scalarQuotient (I : Ideal A₀) [I.IsHopfIdeal F]
    (d₀ : Cocharacter F (Spec[F] (A₀ ⧸ I))) :
    cocharPush (scalarQuotient F k I) (cocharExt k d₀) =
      cocharExt k (cocharPush (Bialgebra.Quotient.mkBialgHom I) d₀) := by
  apply cocharExt_unique
  intro a
  rw [cocharAlg_cocharPush, scalarQuotient_tmul, cocharAlg_cocharExt_one_tmul,
    cocharAlg_cocharPush, Bialgebra.Quotient.mkBialgHom_apply]

/-- Cocharacters defined over F of the ambient group that factor
through the geometric subgroup already do so over F. -/
theorem cocharFactorsThrough_extendIdeal_iff (I : Ideal A₀)
    (c₀ : Cocharacter F (Spec[F] A₀)) :
    CocharFactorsThrough (extendIdeal F k I) (cocharExt k c₀) ↔ CocharFactorsThrough I c₀ := by
  constructor
  · intro h a ha
    have hm := Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀)).toRingHom ha
    change (1 : k) ⊗ₜ[F] a ∈ extendIdeal F k I at hm
    have he : cocharAlg (A := (k ⊗[F] A₀)) k (cocharExt k c₀) (1 ⊗ₜ[F] a) = 0 := h _ hm
    rw [cocharAlg_cocharExt_one_tmul] at he
    ext i
    apply (algebraMap F k).injective
    change (Algebra.ofId F k) ((cocharAlg F c₀ a).coeff i) = _
    rw [← laurentMap_coeff, he]
    simp
  · intro h
    change extendIdeal F k I ≤ RingHom.ker (cocharAlg (A := (k ⊗[F] A₀)) k (cocharExt k c₀)).toRingHom
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change cocharAlg (A := (k ⊗[F] A₀)) k (cocharExt k c₀) (1 ⊗ₜ[F] a) = 0
    rw [cocharAlg_cocharExt_one_tmul, h a ha, map_zero]

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- The relative form of cocharacter descent, on a Hopf quotient. -/
theorem WeightFiltration.FilDefinedOver.descend_in_ideal (I : Ideal A₀) [I.IsHopfIdeal F]
    [_root_.IsReduced ((k ⊗[F] A₀) ⧸ extendIdeal F k I)]
    (hF : FilDefinedOver F c) (hI : CocharFactorsThrough (extendIdeal F k I) c) :
    ∃ g : WithConv ((k ⊗[F] A₀) →ₐ[k] k), KillsIdeal k (k ⊗[F] A₀) (extendIdeal F k I) g ∧
      g ∈ uniSubgroup (A := (k ⊗[F] A₀)) k k c ∧ RationalCochar (A₀ := A₀) F (cocharConj (A := (k ⊗[F] A₀)) g c) := by
  let f : (k ⊗[F] A₀) →ₐc[k] (k ⊗[F] (A₀ ⧸ I)) := scalarQuotient F k I
  have hf : Function.Surjective f := scalarQuotient_surjective F k I
  obtain ⟨d, rfl⟩ := exists_cocharPush_of_ker f hf (scalarQuotient_ker F k I) hI
  have := isReduced_tensorQuotient F k I
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F I) Ideal.Quotient.mk_surjective
  have hd : FilDefinedOver F d := hF.restrict f hf fun a => ⟨_, scalarQuotient_tmul F k I 1 a⟩
  obtain ⟨u, hu, d₀, hd₀⟩ := hd.exists_uni_conj
  refine ⟨kPointsPullHom (k := k) f u, ?_, kPointsPullHom_mem_uniSubgroup_cocharPush f d hu, ?_⟩
  · intro x hx
    rw [← scalarQuotient_ker] at hx
    change f x = 0 at hx
    change u.ofConv (f x) = 0
    rw [hx, map_zero]
  · rw [← cocharPush_cocharConj, ← hd₀]
    exact ⟨_, (cocharExt_push_scalarQuotient I d₀).symm⟩

/-- No ground-field model for the ambient parabolic or smoothness of
the ambient group is required. -/
theorem IsDefinedOver.descend_cocharacter (hH : IsDefinedOver F H)
    (hF : FilDefinedOver F c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H) :
    ∃ g ∈ H, g ∈ dynamicUnipotent k (k ⊗[F] A₀) c ∧
      RationalCochar F (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) := by
  obtain ⟨I, hI, he⟩ := hH.exists_hopfIdeal
  have : _root_.IsReduced ((k ⊗[F] A₀) ⧸ extendIdeal F k I) := by
    rw [← he]
    infer_instance
  have hc' : CocharFactorsThrough (extendIdeal F k I) c := by
    rw [← he, cocharFactorsThrough_iff_forall_cocharEval]
    exact fun t x hx => hx _ (hc t)
  obtain ⟨u, hu, hu', hr⟩ := FilDefinedOver.descend_in_ideal I hF hc'
  refine ⟨Spec.mapMulEquiv u, ?_, (mem_dynamicUnipotent_mapMulEquiv_iff k (k ⊗[F] A₀) c _).mpr hu', hr⟩
  rw [← he] at hu
  exact hH.1 u hu

end AlgebraicGeometry.GroupScheme

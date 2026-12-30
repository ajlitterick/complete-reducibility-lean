import Papers.OnRelativeCompleteReducibility.Rationality.Descent.ScalarRestriction
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Representatives

/-! # The Levi over the ground field

The geometric group here is the scalar extension of the quotient by
the ground-field Levi ideal. Its coordinate algebra is canonically
isomorphic to the quotient by the geometric Levi ideal.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable (I : Ideal A₀) [I.IsHopfIdeal F]

theorem affinePoints_range_of_leviIdeal (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) :
    (affinePoints (scalarQuotient F k I)).range = dynamicLevi k (k ⊗[F] A₀) c := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective x
  rw [mem_affinePoints_range_iff _ (scalarQuotient_surjective F k I), scalarQuotient_ker,
    ← he, killsIdeal_levi_iff_mem]

noncomputable def leviQuotientEquiv (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) :
    (k ⊗[F] (A₀ ⧸ I)) ≃ₐc[k] ((k ⊗[F] A₀) ⧸ dynamicLeviIdeal k (k ⊗[F] A₀) c) :=
  (quotBialgEquivOfKerEq (scalarQuotient F k I) (scalarQuotient_surjective F k I) _
    ((scalarQuotient_ker F k I).trans he.symm)).symm

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem isReductive_scalarQuotient_levi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) : IsReductive k (Spec[k] (k ⊗[F] (A₀ ⧸ I))) := by
  have := isReduced_of_isReductive hG
  have := isReduced_dynamicLevi c
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F I) Ideal.Quotient.mk_surjective
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (dynamicLeviIdeal k (k ⊗[F] A₀) c))
    Ideal.Quotient.mk_surjective
  let e := leviQuotientEquiv I he
  have : _root_.IsReduced (k ⊗[F] (A₀ ⧸ I)) :=
    isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective
  exact isReductive_of_bialgEquiv e (isReductive_dynamicLevi_of_isReductive hG c)

theorem connectedSpace_scalarQuotient_levi [ConnectedSpace (Spec ↧(k ⊗[F] A₀))] [_root_.IsReduced (k ⊗[F] A₀)]
    (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) : ConnectedSpace (Spec ↧(k ⊗[F] (A₀ ⧸ I))) := by
  have : IsDomain (k ⊗[F] A₀) := (connectedSpace_spec_iff_isDomain k (k ⊗[F] A₀)).mp inferInstance
  have := isDomain_dynamicLevi c
  let e := leviQuotientEquiv I he
  have : IsDomain (k ⊗[F] (A₀ ⧸ I)) :=
    Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F I) Ideal.Quotient.mk_surjective
  exact (connectedSpace_spec_iff_isDomain k (k ⊗[F] (A₀ ⧸ I))).mpr inferInstance

theorem IsDefinedOver.intersection_levi (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hc : RationalIn F K c) (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) :
    IsDefinedOver (k := k) (A₀ := A₀ ⧸ I) F ((K.preimage (scalarQuotient F k I)).pointsSubgroup (baseSpec k)) := by
  apply IsDefinedOver.preimage_scalarQuotient
  rw [affinePoints_range_of_leviIdeal I he]
  exact hf.inf_levi hc.1 hc.eval_mem

end AlgebraicGeometry.GroupScheme

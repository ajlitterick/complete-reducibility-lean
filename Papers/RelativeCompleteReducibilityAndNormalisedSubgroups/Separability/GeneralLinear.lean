import AlgGroups.Structure.Lie.Separability.GeneralLinear
import AlgGroups.Structure.Lie.Separability.ReductivePair
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.RelativeCriterion

/-! # Gruchot–Litterick–Röhrle, Theorem 5 -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
local notation:max "A" => GLHopf k (Fin n)

/-- **Journal Theorem 5.** Choosing a basis identifies V with kⁿ. -/
theorem theorem_5 (K : Ideal A) [K.IsHopfIdeal k]
    (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : Subgroup (WithConv (A →ₐ[k] k)))
    (hn : H ≤ normaliserPoints k (Ideal.comap (Ideal.Quotient.mk K)
      (identityComponentIdeal k (A ⧸ K))))
    (hp : IsReductivePairFor K H) (hss : IsSemisimpleAd K H) :
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K)
      (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  theorem_5_1 (glHopf_isReductive k n) K hK H hn
    (isSeparableFor_of_reductivePair K H hK hn hp (gl_separable H)) hss

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

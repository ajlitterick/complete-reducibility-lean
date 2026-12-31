import CompleteReducibility.Relative.Rationality.Semisimplification
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviImageInterval
import Papers.OnRelativeCompleteReducibility.Rationality.Theorems

/-! # The semisimplification supplied by a minimal rational parabolic -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k]

variable [Algebra.FiniteType F A₀]

theorem minimalRationalOvergroup_iff_leviImage (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c) ↔
      RationalIrreducibleInLevi F K (leviImage c H) c := by
  exact (minimal_overgroup_iff_leviImage (p := IsRationalParabolic F K) hG
    (fun _ h => h.geometric.isRParabolic) hh).trans
      (minimalRationalOvergroup_iff hG hc
        ((leviImage_le c H).trans (dynamicLevi_le_dynamicParabolic _ _ _)))

/-- In a connected ambient group the equivalence is literally
Definition 5.1 inside the F-Levi, with acting subgroup K ∩ L. -/
theorem minimalRationalOvergroup_iff_irreducible_image [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    {c₀ : Cocharacter F (Spec[F] A₀)}
    (hc : (cocharExt k c₀).hom ∈ K.pointsSubgroup (Gm k))
    (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀)) :
    IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) (cocharExt k c₀)) ↔
      IsRelativelyIrreducibleInLeviOver F K (leviImage (cocharExt k c₀) H) c₀ :=
  (minimalRationalOvergroup_iff_leviImage hG ⟨⟨c₀, rfl⟩, hc⟩ hh).trans
    (relativeIrreducible_inLeviOver_iff hG hf hc (leviImage_le _ _)).symm

end AlgebraicGeometry.GroupScheme

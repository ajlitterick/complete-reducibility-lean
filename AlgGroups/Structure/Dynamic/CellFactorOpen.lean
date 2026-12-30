import AlgGroups.Structure.Dynamic.OpenCellFactorization

/-! # Open conditions on the contracting factor of a parabolic cell -/

open CategoryTheory AlgebraicGeometry WithConv MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  {K J : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q M S : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c d : Cocharacter k (Spec[k] A)}

variable [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- Pull an open condition on the first factor back to a condition
on the product in the ambient group. -/
theorem exists_open_cell_fst (c : Cocharacter k (Spec[k] A))
    {V : Set (Spec ↧A)} (hv : IsOpen V) :
    ∃ W : Set (Spec ↧A), IsOpen W ∧
      ∀ u ∈ dynamicUnipotent k A c.neg, ∀ p ∈ dynamicParabolic k A c,
        (u * p).left (⊥ : PrimeSpectrum k) ∈ W ↔ u.left (⊥ : PrimeSpectrum k) ∈ V := by
  let U := dynamicUnipotentScheme k A c.neg
  let P := dynamicParabolicScheme k A c
  let f : U.carrier ⊗ P.carrier ⟶ Spec[k] A := (U.incl ⊗ₘ P.incl) ≫ μ[Spec[k] A]
  let g : U.carrier ⊗ P.carrier ⟶ Spec[k] A := fst _ _ ≫ U.incl
  have ho : IsOpenImmersion f.left := isOpenImmersion_cellMul c
  refine ⟨f.left '' (g.left ⁻¹' V),ho.base_open.isOpenMap _
    (hv.preimage g.left.continuous),?_⟩
  rw [← dynamicUnipotentScheme_pointsSubgroup,← dynamicParabolicScheme_pointsSubgroup]
  rintro _ ⟨u,rfl⟩ _ ⟨p,rfl⟩
  have he : lift u p ≫ f = (u ≫ U.incl) * (p ≫ P.incl) := lift_cellMul c u p
  have hg : lift u p ≫ g = u ≫ U.incl := by
    dsimp only [g]
    rw [← Category.assoc,lift_fst]
  change ((u ≫ U.incl) * (p ≫ P.incl)).left (⊥ : PrimeSpectrum k) ∈
    f.left '' (g.left ⁻¹' V) ↔ (u ≫ U.incl).left (⊥ : PrimeSpectrum k) ∈ V
  rw [← he,← hg]
  let z := (lift u p).left (⊥ : PrimeSpectrum k)
  change f.left z ∈ f.left '' (g.left ⁻¹' V) ↔ g.left z ∈ V
  have hi := ho.base_open.toIsEmbedding.injective
  constructor
  · rintro ⟨x,hx,h⟩
    have hx' := hi h
    subst x
    exact hx
  intro h
  exact ⟨_,h,rfl⟩

end AlgebraicGeometry.GroupScheme

import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitTensorPoints

/-! # Theorem 1.1 in tensor-product coordinates -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k K.carrier} {I : Type*}
  {v w : I → Points (Spec[k] A) (baseSpec k)}

open RelativeOrbit
open scoped TupleConj

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Points of the product in scheme coordinates. -/
noncomputable abbrev productTuple (y : TupleRing k A n →ₐ[k] k) :=
  pointEquiv k A ∘ tuplePointsEquiv y

theorem isClosedOrbit_iff_scheme (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (y : TupleRing k A n →ₐ[k] k) :
    IsClosedOrbit (rawGroup H) y ↔ IsZariskiClosedTupleOrbit H (productTuple y) := by
  rw [RelativeOrbit.isClosedOrbit_iff,zariskiClosedTupleOrbit_iff,productTuple,raw_comp]

variable [IsAlgClosed k]

/-- Theorem 1.1 of *On relative complete reducibility* (cited
there). The acting subgroup of G(k) is the group of k-points of
K, acting on Spec of the tensor product of n copies of A. -/
theorem theorem_1_1 (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (y : TupleRing k A n →ₐ[k] k) (hy : IsGenericTuple k A H (productTuple y)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      IsClosedOrbit (rawGroup (K.pointsSubgroup (baseSpec k))) y :=
  (hy.relativeCR_iff_closed hG hK).trans (isClosedOrbit_iff_scheme _ y).symm

theorem relativeCR_product_iff_closed (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (y : TupleRing k A n →ₐ[k] k) :
    IsRelativelyGCompletelyReducible k A K (tupleSubgroup (productTuple y)) ↔
      IsClosedOrbit (rawGroup (K.pointsSubgroup (baseSpec k))) y :=
  (relativeCR_iff_zariskiClosedTupleOrbit hG hK).trans (isClosedOrbit_iff_scheme _ y).symm

/-- The concrete finite witness works for all reductive K at once. -/
theorem exists_uniform_product_test (hG : IsReductive k (Spec[k] A))
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    ∃ (m : ℕ) (y : TupleRing k A (Fin m) →ₐ[k] k),
      Function.Injective (productTuple y) ∧ (∀ i, productTuple y i ∈ H) ∧
      IsGenericTuple k A H (productTuple y) ∧
      ∀ K : ClosedSubgroupScheme (Spec[k] A), K.IsReductive k →
        (IsRelativelyGCompletelyReducible k A K H ↔
          IsClosedOrbit (rawGroup (K.pointsSubgroup (baseSpec k))) y) := by
  obtain ⟨m,v,hv,hh,hg,_⟩ := exists_uniform_relative_orbit_test hG H
  let y : TupleRing k A (Fin m) →ₐ[k] k := tuplePointsEquiv.symm (raw v)
  have he : productTuple y = v := by
    rw [productTuple,show tuplePointsEquiv y = raw v from Equiv.apply_symm_apply _ _,raw_apply]
  refine ⟨m,y,he.symm ▸ hv,he.symm ▸ hh,he.symm ▸ hg,fun _ hK => ?_⟩
  exact theorem_1_1 hG hK y (he.symm ▸ hg)

end AlgebraicGeometry.GroupScheme

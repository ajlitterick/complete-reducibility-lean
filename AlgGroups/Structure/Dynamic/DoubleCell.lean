import AlgGroups.Structure.Dynamic.OpenCellFactorization

/-!
# Two translates of a nonempty open set

In a connected reduced group over an algebraically closed field,
every point is x⁻¹y with x and y in a prescribed nonempty open.
For the open cell U(−c) P(c) this gives P(c) U(−c) P(c) = G.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

/-- A nonempty open of the connected group contains two points with any
prescribed quotient. A regular function cuts out a smaller principal
open. Multiply it by its right translate and use density of k-points. -/
theorem exists_mul_mem_open (g : Points (Spec[k] A) (baseSpec k))
    {V : Set (Spec ↧A)} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ x : Points (Spec[k] A) (baseSpec k),
      x.left (⊥ : PrimeSpectrum k) ∈ V ∧ (x * g).left (⊥ : PrimeSpectrum k) ∈ V := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hz hV
  have h : a ≠ 0 := fun he => ha (he ▸ zero_mem _)
  obtain ⟨b, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  have h' := (map_ne_zero_iff _ (rightTransAlgEquiv b).injective).mpr h
  obtain ⟨f, hf⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (mul_ne_zero h h')
  rw [map_mul, mul_ne_zero_iff] at hf
  let y := WithConv.toConv f
  refine ⟨Spec.mapMulEquiv y, hs ((mapMulEquiv_mem_basicOpen_iff _ _).mpr hf.1), ?_⟩
  rw [← map_mul]
  refine hs ((mapMulEquiv_mem_basicOpen_iff (y * b) a).mpr ?_)
  rw [← comp_rightTransAlgHom]
  exact hf.2

/-- Every point has form p u q with p,q in P(c) and u in U(−c).
This factorisation also applies inside a connected nonreductive subgroup. -/
theorem exists_parabolic_unipotent_parabolic (c : Cocharacter k (Spec[k] A))
    (g : Points (Spec[k] A) (baseSpec k)) :
    ∃ p ∈ dynamicParabolic k A c, ∃ u ∈ dynamicUnipotent k A c.neg,
      ∃ q ∈ dynamicParabolic k A c, g = p * u * q := by
  have h := (mem_range_cellMul_iff c 1).mpr ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  obtain ⟨x, hx, hg⟩ := exists_mul_mem_open g
    (isOpenImmersion_cellMul c).base_open.isOpen_range ⟨_, h⟩
  obtain ⟨a, ha, p, hp, he⟩ := (mem_range_cellMul_iff c x).mp hx
  obtain ⟨b, hb, q, hq, he'⟩ := (mem_range_cellMul_iff c _).mp hg
  refine ⟨p⁻¹, inv_mem hp, a⁻¹ * b, mul_mem (inv_mem ha) hb, q, hq, ?_⟩
  rw [he] at he'
  calc
    g = (a * p)⁻¹ * (a * p * g) := (inv_mul_cancel_left _ _).symm
    _ = _ := by rw [he']; group

end AlgebraicGeometry.GroupScheme

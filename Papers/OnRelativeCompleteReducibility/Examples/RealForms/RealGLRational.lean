import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealGLGeometry
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.FullLevi

/-! # The real parabolic family of the exchanged product

The two geometric flags must be complex conjugates. Thus one complex
flag determines the real parabolic, with its entire containment order.
-/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.WeilGL

variable {n : ℕ}

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n}
  {P Q : Subgroup (Pt n)} {U V : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

noncomputable abbrev ambient (R : Type) [CommRing R] [HopfAlgebra ℝ R] :=
  ClosedSubgroupScheme.top (Spec[ℂ] (ℂ ⊗[ℝ] R))

theorem connected [Algebra.FiniteType ℝ R] (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n) : ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) := by
  have := domain n
  have : IsDomain (ℂ ⊗[ℝ] R) := Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  exact (connectedSpace_spec_iff_isDomain ℂ (ℂ ⊗[ℝ] R)).mpr inferInstance

theorem second_of_defined (ht : ∀ x, Paired e.toBialgHom x (twist x))
    (h : IsDefinedOver ℝ (product e P Q)) : Q = P.comap (conjugate n) := by
  have stable (x y : Pt n) (hx : x ∈ P) (hy : y ∈ Q) :
      conjugate n y ∈ P ∧ conjugate n x ∈ Q := by
    obtain ⟨z, hz⟩ := (components n).surjective (x, y)
    have hw := stable_of_defined ht h (x := z)
      ((mem_product z).mpr (by rw [hz]; exact ⟨hx, hy⟩))
    rw [mem_product, components_twist, hz] at hw
    exact hw
  ext y
  refine ⟨fun hy => (stable _ _ P.one_mem hy).1, fun hy => ?_⟩
  have := (stable (conjugate n y) _ hy Q.one_mem).2
  rwa [conjugate_twice] at this

/-- Pair a complex subgroup with its complex conjugate. -/
noncomputable def descend (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n) (P : Subgroup (Pt n)) :=
  product e P (P.comap (conjugate n))

theorem descend_le_iff : descend e P ≤ descend e Q ↔ P ≤ Q := by
  rw [descend, descend, product_le_iff]
  exact ⟨And.left, fun h => ⟨h, Subgroup.comap_mono h⟩⟩

theorem descend_top : descend e ⊤ = ⊤ := by
  rw [descend, Subgroup.comap_top, product_top]

theorem descend_eq_top_iff : descend e P = ⊤ ↔ P = ⊤ := by
  rw [← top_le_iff, ← descend_top (e := e), descend_le_iff, top_le_iff]

variable [Algebra.FiniteType ℝ R]

theorem defined_ambient (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n) :
    IsDefinedOver ℝ ((ambient R).pointsSubgroup (baseSpec ℂ)) := by
  have := isReduced_of_isReductive (reductive_model e (reductive n))
  rw [ambient, ClosedSubgroupScheme.top_pointsSubgroup]
  exact definedOver_top

theorem rational_descend (ht : ∀ x, Paired e.toBialgHom x (twist x))
    (hp : IsRParabolic ℂ (D n) P) : IsRationalParabolic ℝ (ambient R) (descend e P) := by
  have := connected e
  have hg := reductive_model e (reductive n)
  have h : IsRParabolic ℂ (ℂ ⊗[ℝ] R) (descend e P) :=
    (geometric_iff e).mpr ⟨_, _, hp, conjugate_parabolic hp, rfl⟩
  apply (isRationalParabolic_iff hg (defined_ambient e)).mpr
  refine ⟨isRelativeRParabolic_top_iff.mpr h, defined_parabolic_of_stable ht h ?_⟩
  intro x hx
  rw [descend, mem_product] at hx ⊢
  rw [components_twist]
  exact ⟨hx.2, by simpa only [Subgroup.mem_comap, conjugate_twice] using hx.1⟩

theorem rational_iff (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    IsRationalParabolic ℝ (ambient R) U ↔
      ∃ P, IsRParabolic ℂ (D n) P ∧ U = descend e P := by
  have := isReduced_of_isReductive (reductive_model e (reductive n))
  constructor
  · intro hu
    obtain ⟨P, Q, hp, _, rfl⟩ := (geometric_iff e).mp hu.geometric.isRParabolic
    exact ⟨P, hp, by rw [second_of_defined ht hu.defined]; rfl⟩
  · rintro ⟨P, hp, rfl⟩
    exact rational_descend ht hp

end AlgebraicGeometry.GroupScheme.RealForm.WeilGL

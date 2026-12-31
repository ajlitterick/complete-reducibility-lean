import AlgGroups.Structure.Morphisms.Quotient.NormaliserQuotient
import AlgGroups.Structure.Subgroups.IntegralComponent
import AlgGroups.Structure.Subgroups.ReducedNormaliser
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Monomial

/-! # Two geometric points in the normaliser quotient -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk T) (identityComponentIdeal k (A ⧸ T))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
local notation:max "Bpts" B:max => WithConv (B →ₐ[k] k)

omit [CharP k 2] in
theorem torus_reductive : IsReductive k (Spec[k] (A ⧸ T)) :=
  (isReductive_quotient_of_eq _ _ (centraliserIdeal_maximalTorus_eq_self
    (isReductive_sl k 2) T (isMaxTorusIdeal_slTorus k 1))
    (isReductive_centraliser_of_isTorus (isReductive_sl k 2) T
      (isMaxTorusIdeal_slTorus k 1).isTorus)).2

omit [CharP k 2] in
private theorem component_eq : I₀ = T :=
  component_comap_of_domain (k := k) T

omit [CharP k 2] in
theorem normaliser_range : (inc Rₙ).range = normalizer (D : Set Pt) := by
  have same (J : Ideal A) (hj : J = T) :
      normaliserPoints k J = normaliserPoints k T := by subst J; rfl
  have : IsDomain (A ⧸ I₀) := by rw [component_eq]; infer_instance
  have : (I₀).IsHopfIdeal k := (comap_mk_hopfIdeal_properties (k := k) T (identityComponentIdeal k (A ⧸ T))).1
  exact (inc_range Rₙ).trans ((reduced_normaliser (k := k) I₀).2.trans
    ((same I₀ component_eq).trans (normaliser_points_eq T)))

omit [CharP k 2] in
theorem centraliser_eq : centraliserPoints k I₀ = D := by
  have same (J : Ideal A) (hj : J = T) :
      centraliserPoints k J = centraliserPoints k T := by subst J; rfl
  rw [same _ component_eq]
  have he := centraliserIdeal_maximalTorus_eq_self
    (isReductive_sl k 2) T (isMaxTorusIdeal_slTorus k 1)
  ext x
  change x ∈ killSubgroup (k := k) (centraliserIdeal k A T) ↔ _
  rw [mem_killSubgroup_iff,mem_killSubgroup_iff,he]

theorem two_points {B : Type u} [CommRing B] [HopfAlgebra k B]
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π)) (hk : (pull π).ker = Cₙ) :
    ∃ w : Bpts B, w ≠ 1 ∧ ∀ y : Bpts B, y = 1 ∨ y = w := by
  have he (x : Npts) : pull π x = 1 ↔ inc Rₙ x ∈ D := by
    rw [← MonoidHom.mem_ker,hk,mem_comap,centraliser_eq]
  obtain ⟨s,hs',hs₀,hx⟩ := two_cosets (k := k)
  obtain ⟨u,hu⟩ := (normaliser_range (k := k)).ge hs'
  refine ⟨(pull π u)⁻¹,fun h => hs₀ (hu ▸ (he u).mp (inv_eq_one.mp h)),fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hs y
  rcases hx _ (normaliser_range.le ⟨x,rfl⟩) with h|h
  · exact .inl ((he x).mpr h)
  · exact .inr (eq_inv_of_mul_eq_one_left (by rw [← map_mul,he,map_mul,hu];exact h))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

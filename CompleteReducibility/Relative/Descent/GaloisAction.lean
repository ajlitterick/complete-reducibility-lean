import AlgGroups.Structure.Rationality.Apartment
import AlgGroups.Structure.Rationality.FiniteDefinition
import CompleteReducibility.Relative.Descent.Instability

/-! # The finite Galois action on rational cocharacters -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F k] [CommRing A] [HopfAlgebra F A] [IsAlgClosed k]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {c d : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)

private theorem twist_mem_levi (γ : k ≃ₐ[F] k) (x : Pt)
    (hx : Spec.mapMulEquiv x ∈ dynamicLevi k Gr c) :
    Spec.mapMulEquiv (twist γ x) ∈ dynamicLevi k Gr (twistCochar γ c) := by
  rw [← killsIdeal_levi_iff_mem,killsIdeal_dynamicLeviIdeal_iff_commute] at hx ⊢
  intro t
  obtain ⟨u,rfl⟩ := twist_units_surj γ t
  rw [← twist_eval,← map_mul,← map_mul,hx]

theorem twist_le_levi (γ : k ≃ₐ[F] k) (h : dynamicLevi k Gr c ≤ dynamicLevi k Gr d) :
    dynamicLevi k Gr (twistCochar γ c) ≤ dynamicLevi k Gr (twistCochar γ d) := by
  intro y hy
  obtain ⟨x,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective y
  have hi := twist_mem_levi γ⁻¹ x hy
  rw [twistCochar_mul,inv_mul_cancel,twistCochar_one] at hi
  have hz := twist_mem_levi γ _ (h hi)
  rwa [twist_mul,mul_inv_cancel,twist_one] at hz

variable [Algebra F E] [Algebra E k] [IsScalarTower F E k] [Normal F E]

omit [IsAlgClosed k] in
theorem twist_pointOver (γ : k ≃ₐ[F] k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    {x : Pt} (hx : x ∈ pointsOver E K) :
    twist γ x ∈ pointsOver E K := by
  refine mem_pointsOver.mpr ⟨twist_mem γ hf hx.1,fun a => ?_⟩
  obtain ⟨u,hu⟩ := (mem_pointsOver.mp hx).2 a
  exact ⟨γ.restrictNormal E u, by rw [twist_apply, hu, AlgEquiv.restrictNormal_commutes]⟩

theorem YIn.twist (γ : k ≃ₐ[F] k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hc : YIn E K c) : YIn E K (twistCochar γ c) :=
  ⟨hc.1.twist γ,twistCochar_mem γ hf hc.2⟩

variable [Normal F k]

noncomputable def actOver (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (σ : E ≃ₐ[F] E) (x : YOver E K) : YOver E K :=
  ⟨_,x.2.twist (σ.liftNormal k) hf⟩

variable (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))

theorem actOver_mul (σ δ : E ≃ₐ[F] E) (x : YOver E K) :
    actOver hf σ (actOver hf δ x) = actOver hf (σ * δ) x := by
  apply Subtype.ext
  change twistCochar _ (twistCochar _ _) = twistCochar _ _
  rw [twistCochar_mul]
  apply x.2.1.twist_eq
  rw [AlgEquiv.restrict_liftNormal]
  exact (map_mul (AlgEquiv.restrictNormalHom E) _ _).trans
    (congrArg₂ (· * ·) (σ.restrict_liftNormal k) (δ.restrict_liftNormal k))

theorem actOver_one (x : YOver E K) : actOver hf 1 x = x := by
  apply Subtype.ext
  exact (x.2.1.twist_eq (δ := 1) (γ := (1 : E ≃ₐ[F] E).liftNormal k)
    ((AlgEquiv.restrict_liftNormal _ _).trans (map_one
      (AlgEquiv.restrictNormalHom (K₁ := k) (F := F) E)).symm)).trans (twistCochar_one x.val)

end AlgebraicGeometry.GroupScheme

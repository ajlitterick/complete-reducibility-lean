import Papers.OnRelativeCompleteReducibility.Rationality.Intervals

/-! # Theorem 5.7 for rational cocharacters -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- Version for signed opposites without any assumption on K. -/
theorem rational_maximal_iff_reconstructed (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) :
    (∀ P, IsMaximalRationalParabolic F K P → H ≤ P →
      ∃ Q, RationalPartner F K P Q ∧ H ≤ Q) ↔
    (∀ P, IsReconstructedRationalParabolic F K P → H ≤ P →
      ∃ Q, RationalPartner F K P Q ∧ H ≤ Q) := by
  refine ⟨fun h P hP hp => ?_, fun h P hP => h P hP.reconstructed⟩
  apply (rationalWitness_iff_exists_partner hp).mp
  rw [hP.2]
  apply RationalWitness.sInf_of_le hG hP.1
  rintro Q ⟨hQ, hle⟩
  exact ⟨(rationalWitness_iff_exists_partner (hp.trans hle)).mpr
    (h Q hQ (hp.trans hle)), hle⟩

/-- A family test with corrected common-Levi opposition. -/
def CommonLeviTest (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
    (p : Subgroup (Points (Spec[k] A) (baseSpec k)) → Prop)
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) : Prop :=
  ∀ P, p P → H ≤ P → ∃ Q, p Q ∧ H ≤ Q ∧ IsRLeviOf k A (P ⊓ Q) P ∧ IsRLeviOf k A (P ⊓ Q) Q

/-- Move the corrected opposition test to signed representatives.
Invariance of the family is only used in the signed-to-common direction. -/
theorem commonLeviTest_iff_signed (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : K.IsReductive k)
    {p : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) → Prop} (hsub : ∀ P, p P → IsRationalParabolic F K P)
    (hinv : ∀ {P Q}, RationalPartner F K P Q → p P → p Q) :
    CommonLeviTest k (k ⊗[F] A₀) p H ↔
      ∀ P, p P → H ≤ P → ∃ Q, RationalPartner F K P Q ∧ H ≤ Q := by
  constructor
  · intro h P hP hp
    obtain ⟨Q, hQ, hq, hL⟩ := h P hP hp
    exact ⟨Q, (rationalPartner_iff_common_levi hG hK (hsub P hP) (hsub Q hQ)).mpr hL, hq⟩
  · intro h P hP hp
    obtain ⟨Q, hQ, hq⟩ := h P hP hp
    exact ⟨Q, hinv hQ hP, hq, hQ.geometric.isRLeviOf_left, hQ.geometric.isRLeviOf_right⟩

/-- Theorem 5.7. Rationality of K is unnecessary with the family defined
using rational cocharacters. Both groups may be disconnected. -/
theorem theorem_5_7 (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : K.IsReductive k) :
    CommonLeviTest k (k ⊗[F] A₀) (IsMaximalRationalParabolic F K) H ↔
      CommonLeviTest k (k ⊗[F] A₀) (IsReconstructedRationalParabolic F K) H := by
  rw [commonLeviTest_iff_signed hG hK (p := IsMaximalRationalParabolic F K)
    (fun _ h => h.prop.1) (fun h => h.maximal hG),
    commonLeviTest_iff_signed hG hK (p := IsReconstructedRationalParabolic F K)
      (fun _ h => h.1) (fun h => h.reconstructed hG)]
  exact rational_maximal_iff_reconstructed hG

end AlgebraicGeometry.GroupScheme

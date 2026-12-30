import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Intervals
import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Gluing
import Papers.OnRelativeCompleteReducibility.Rationality.Maximal

/-! # Remark 5.8 with two genuinely different families

The variant of Theorem 5.7 about all defined relative parabolics
holds even when the two maximal families differ. Opposition means
a common R-Levi of both parabolics throughout.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem definedWitness_iff_exists_partner (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hp : IsDefinedOver F P) (hh : H ≤ P) :
    DefinedWitness F K P H ↔ ∃ Q, DefinedPartner F K P Q ∧ H ≤ Q := by
  have := isReduced_of_isReductive hG
  constructor
  · rintro ⟨a, rfl, hl, ht⟩
    exact ⟨_, ⟨⟨a, rfl, rfl⟩, hp, isDefinedOver_opposite hG hp hl⟩,
      ((le_dynamicLevi_iff (K.cocharacter k a)).mp ht).2⟩
  · rintro ⟨_, ⟨⟨a, rfl, rfl⟩, _, hq⟩, ht⟩
    exact ⟨a, rfl, isDefinedOver_levi_of_opposite hp hq,
      (le_dynamicLevi_iff _).mpr ⟨hh, ht⟩⟩

/-- The signed version needs no reductivity assumption on K. -/
theorem defined_maximal_iff_reconstructed (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    (∀ P, IsMaximalDefinedParabolic F K P → H ≤ P →
      ∃ Q, DefinedPartner F K P Q ∧ H ≤ Q) ↔
    (∀ P, IsReconstructedDefinedParabolic F K P → H ≤ P →
      ∃ Q, DefinedPartner F K P Q ∧ H ≤ Q) := by
  refine ⟨fun h P hp hh => ?_, fun h P hp => h P hp.reconstructed⟩
  apply (definedWitness_iff_exists_partner hG hp.1.2 hh).mp
  apply DefinedWitness.of_sInf hG hK hp.1 hp.2
  rintro Q ⟨hq, hle⟩
  exact ⟨hq.prop.1, (definedWitness_iff_exists_partner hG hq.prop.1.2 (hh.trans hle)).mpr
    (h Q hq (hh.trans hle))⟩

omit [Algebra.FiniteType F A₀] in
theorem commonLeviTest_iff_defined_partner (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : K.IsReductive k)
    {p : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) → Prop} (hsub : ∀ P, p P → IsDefinedParabolic F K P)
    (hinv : ∀ {P Q}, DefinedPartner F K P Q → p P → p Q) :
    CommonLeviTest k (k ⊗[F] A₀) p H ↔
      ∀ P, p P → H ≤ P → ∃ Q, DefinedPartner F K P Q ∧ H ≤ Q := by
  constructor
  · intro h P hp hh
    obtain ⟨Q, hq, ht, hl⟩ := h P hp hh
    exact ⟨Q, ⟨(isRelativeParabolicPartner_iff_common_levi hG hK
      (hsub P hp).1 (hsub Q hq).1).mpr hl, (hsub P hp).2, (hsub Q hq).2⟩, ht⟩
  · intro h P hp hh
    obtain ⟨Q, hq, ht⟩ := h P hp hh
    exact ⟨Q, hinv hq hp, ht, hq.1.isRLeviOf_left, hq.1.isRLeviOf_right⟩

/-- Theorem 5.7 using the alternative families in Remark 5.8. -/
theorem theorem_5_7_defined (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    CommonLeviTest k (k ⊗[F] A₀) (IsMaximalDefinedParabolic F K) H ↔
      CommonLeviTest k (k ⊗[F] A₀) (IsReconstructedDefinedParabolic F K) H := by
  rw [commonLeviTest_iff_defined_partner hG hK (p := IsMaximalDefinedParabolic F K)
    (fun _ h => h.prop.1) (fun h => h.maximal hG),
    commonLeviTest_iff_defined_partner hG hK (p := IsReconstructedDefinedParabolic F K)
      (fun _ h => h.1) (fun h => h.reconstructed hG)]
  exact defined_maximal_iff_reconstructed hG hf

/-- For connected G even the predicates coincide. -/
theorem maximal_defined_eq_rational [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsMaximalDefinedParabolic F K = IsMaximalRationalParabolic F K := by
  have he : IsDefinedParabolic F K = IsRationalParabolic F K :=
    funext fun _ => propext (isRationalParabolic_iff hG hK).symm
  unfold IsMaximalDefinedParabolic IsMaximalRationalParabolic
  rw [he]

end AlgebraicGeometry.GroupScheme

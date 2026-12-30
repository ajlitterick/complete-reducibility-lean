import Papers.OnRelativeCompleteReducibility.Rationality.Maximal

/-! # Reconstructing rational parabolics and testing complete reducibility

The splitting of a nonmaximal parabolic by a supporting combination
takes place within the rational family. In disconnected groups the
cocharacter test only needs the maximal members among non-Levis.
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

/-- Exclude a point by a rational Levi member or a maximal non-Levi
member. This proof never passes to a geometric maximal member. -/
theorem IsRationalParabolic.separate (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) {x : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (hx : x ∉ P) :
    ∃ Q, IsRationalParabolic F K Q ∧ P ≤ Q ∧ x ∉ Q ∧
      (IsRLevi k (k ⊗[F] A₀) Q ∨ IsMaximalRationalNonLevi F K Q) := by
  have := wellFoundedGT_rParabolic k (k ⊗[F] A₀)
  let D : Set {Q // IsRParabolic k (k ⊗[F] A₀) Q} :=
    {Q | IsRationalParabolic F K Q.val ∧ P ≤ Q.val ∧ x ∉ Q.val}
  obtain ⟨Q, ⟨hQ, hp, hq⟩, hm⟩ := wellFounded_gt.has_min D
    ⟨⟨P, hP.geometric.isRParabolic⟩, hP, le_rfl, hx⟩
  have hall : ∀ S, IsRationalParabolic F K S → Q.val < S → x ∈ S := by
    intro S hs hlt
    by_contra hn
    exact hm ⟨S, hs.geometric.isRParabolic⟩ ⟨hs, hp.trans hlt.le, hn⟩ hlt
  refine ⟨Q.val, hQ, hp, hq, or_iff_not_imp_left.mpr fun hn => ⟨⟨hQ, hn⟩, ?_⟩⟩
  rintro S ⟨hS, hs⟩ hle
  by_contra hrev
  obtain ⟨T, hT, hlt, he⟩ := hQ.exists_strict_inf hG hS hle hs
  exact hq (he.ge (show x ∈ S ⊓ T from
    ⟨hall S hS (lt_of_le_not_ge hle hrev), hall T hT hlt⟩))

theorem IsRationalParabolic.eq_sInf (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) :
    P = sInf {Q | IsRationalParabolic F K Q ∧ P ≤ Q ∧
      (IsRLevi k (k ⊗[F] A₀) Q ∨ IsMaximalRationalNonLevi F K Q)} := by
  refine le_antisymm (le_sInf fun _ h => h.2.1) ?_
  intro x hx
  by_contra hn
  obtain ⟨Q, hQ, hp, hq, hc⟩ := hP.separate hG hn
  exact hq (Subgroup.mem_sInf.mp hx Q ⟨hQ, hp, hc⟩)

theorem rational_criterion_iff_nonLevi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) :
    RelativeCocharacterCriterionOver F K H ↔
      ∀ P, IsMaximalRationalNonLevi F K P → H ≤ P →
        ∃ Q, RationalPartner F K P Q ∧ H ≤ Q := by
  refine ⟨fun h P hP hp => (rationalWitness_iff_exists_partner hp).mp (h P hP.prop.1 hp), ?_⟩
  intro h P hP hp
  rw [hP.eq_sInf hG]
  apply RationalWitness.sInf_of_le hG hP
  rintro Q ⟨hQ, hle, hcase⟩
  refine ⟨(rationalWitness_iff_exists_partner (hp.trans hle)).mpr ?_, hle⟩
  rcases hcase with hl | hm
  · have hh := (hQ.geometric.self_partner_iff_isRLevi hG).mpr hl
    have := isReduced_of_isReductive hG
    exact ⟨Q, hh.descend hG hQ hQ.defined, hp.trans hle⟩
  · exact h Q hm (hp.trans hle)

/-- Strengthened maximal test, valid with disconnected ambient group. -/
theorem rational_criterion_iff_nonLevi_test (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : K.IsReductive k) :
    RelativeCocharacterCriterionOver F K H ↔
      CommonLeviTest k (k ⊗[F] A₀) (IsMaximalRationalNonLevi F K) H := by
  rw [commonLeviTest_iff_signed hG hK (p := IsMaximalRationalNonLevi F K)
    (fun _ h => h.prop.1) (fun h => h.maximalNonLevi hG)]
  exact rational_criterion_iff_nonLevi hG

section Connected

variable [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]

omit [Algebra.FiniteType F A₀] in
theorem isMaximalRationalNonLevi_eq (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) :
    IsMaximalRationalNonLevi F K = IsMaximalRationalParabolic F K := by
  have he : (fun Q => IsRationalParabolic F K Q ∧ ¬ IsRLevi k (k ⊗[F] A₀) Q) =
      (fun Q => IsRationalParabolic F K Q ∧ Q ≠ ⊤) := by
    funext Q
    exact propext (and_congr_right fun hQ => not_congr (hQ.geometric.isRLevi_iff_eq_top hG))
  unfold IsMaximalRationalNonLevi IsMaximalRationalParabolic
  rw [he]

/-- Rational analogue of Lemma 2.2. -/
theorem IsRationalParabolic.reconstructed (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) : IsReconstructedRationalParabolic F K P := by
  refine ⟨hP, le_antisymm (le_sInf fun _ h => h.2) ?_⟩
  intro x hx
  by_contra hn
  obtain ⟨Q, hQ, hp, hq, hc⟩ := hP.separate hG hn
  rcases hc with hl | hm
  · exact hq (((hQ.geometric.isRLevi_iff_eq_top hG).mp hl).ge (Subgroup.mem_top _))
  · rw [isMaximalRationalNonLevi_eq hG] at hm
    exact hq (Subgroup.mem_sInf.mp hx Q ⟨hm, hp⟩)

/-- Theorem 5.6(i) ↔ (ii) in the rational cocharacter formulation. -/
theorem rational_criterion_iff_maximal_test (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : K.IsReductive k) :
    RelativeCocharacterCriterionOver F K H ↔
      CommonLeviTest k (k ⊗[F] A₀) (IsMaximalRationalParabolic F K) H := by
  rw [← isMaximalRationalNonLevi_eq hG]
  exact rational_criterion_iff_nonLevi_test hG hK

end Connected

end AlgebraicGeometry.GroupScheme

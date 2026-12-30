import Papers.OnRelativeCompleteReducibility.Rationality.Descent.StableDescent
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.StableRepresentative
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.EqualRadicals

/-! # Rational enlargement with the same unipotent radical -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

section General

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {J : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {a : Cocharacter k (Spec[k] A)} {g : Points (Spec[k] A) (baseSpec k)}

theorem cocharEval_conj_mem (hg : g ∈ J)
    (ha : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) a t) ∈ J) (t : kˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) a) t)
      ∈ J := by
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  change Spec.mapMulEquiv (cocharEval (k := k) (cocharConj (A := A) u a) t) ∈ J
  rw [cocharEval_cocharConj, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hg (ha t)) (inv_mem hg)

end General

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem IsDefinedOver.inf_relativeParabolic [_root_.IsReduced (k ⊗[F] A₀)]
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hP : IsRelativeRParabolic k (k ⊗[F] A₀) K P) (hp : IsDefinedOver F P) :
    IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ P) := by
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨I, hi⟩ := hp.parabolic_ideal
  refine hK.inf_of_reduced I _ hi (killsIdeal_parabolic_iff_mem _) ?_
  apply isReduced_sup_parabolic
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  exact fun t x hx => hx _ (mapMulEquiv_cocharEval_mem K a t)

/-- In general P can grow. The conjugating subgroup and the
unipotent radical are both controlled. -/
theorem exists_rational_enlargement (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (a : Cocharacter k K.carrier)
    (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a))) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d ∧
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈
        dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a)) ∧
      dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a) ≤ dynamicParabolic k (k ⊗[F] A₀) d ∧
      dynamicUnipotent k (k ⊗[F] A₀) (K.cocharacter k a) = dynamicUnipotent k (k ⊗[F] A₀) d := by
  have := isReduced_of_isReductive hG
  have hJ := hK.inf_relativeParabolic ⟨a, rfl⟩ hp
  obtain ⟨c, hc, hj, hle, hu⟩ := exists_stable_relative hG hK a hp
  obtain ⟨g, hg, hgu, hr⟩ := hJ.descend_stable hc hj (inf_le_right.trans hle)
  have hm := cocharEval_conj_mem hg hj
  have he := dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) c
    (dynamicUnipotent_le_dynamicParabolic _ _ _ hgu)
  exact ⟨_, ⟨hr, (K.exists_cocharacter_iff_hom_mem _).mp
    (K.exists_cocharacter_of_eval_mem _ fun t => (hm t).1)⟩, fun t => (hm t).2, hle.trans he.ge,
    hu.trans (le_antisymm (dynamicUnipotent_antitone hG he.le)
      (dynamicUnipotent_antitone hG he.ge))⟩

/-- Connected G gives equality, so the rational cocharacter family
is exactly the F-defined part of the relative family. -/
theorem isRationalParabolic_iff [ConnectedSpace (Spec ↧(k ⊗[F] A₀))] (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsRationalParabolic F K P ↔ IsRelativeRParabolic k (k ⊗[F] A₀) K P ∧ IsDefinedOver F P := by
  have := isReduced_of_isReductive hG
  refine ⟨fun hp => ⟨hp.geometric, hp.defined⟩, ?_⟩
  rintro ⟨⟨a, rfl⟩, hp⟩
  obtain ⟨d, hd, -, hle, hu⟩ := exists_rational_enlargement hG hK a hp
  exact ⟨d, hd, parabolic_eq_of_unipotent_le hG hle hu.le⟩

end AlgebraicGeometry.GroupScheme

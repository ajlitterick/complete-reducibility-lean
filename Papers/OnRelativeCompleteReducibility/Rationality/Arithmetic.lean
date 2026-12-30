import Papers.OnRelativeCompleteReducibility.Rationality.Family
import Papers.OnRelativeCompleteReducibility.Parabolics.Centralizer

/-! # Arithmetic of rational cocharacters

We detect descent by the universal Laurent point. This permits integer
linear combinations to be proved rational from identities on geometric
units, even over a finite ground field.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

/-- The point of the Laurent polynomial ring comes by base change. -/
theorem rationalCochar_iff :
    RationalCochar F c ↔ extPts F k A₀ (GmHopf k) (toConv (cocharAlg k c)) ∈
      (convPost F A₀ (laurentMap F (Algebra.ofId F k))).range := by
  constructor
  · rintro ⟨c₀, rfl⟩
    refine ⟨toConv (cocharAlg F c₀), ?_⟩
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    rw [convPost_ofConv_apply, extPts_apply]
    exact (cocharAlg_cocharExt_one_tmul k c₀ a).symm
  · rintro ⟨x, hx⟩
    apply WeightFiltration.exists_cocharExt_eq_of_coeff
    intro a n
    refine ⟨(x.ofConv a).coeff n, ?_⟩
    change ((extPts F k A₀ (GmHopf k) (toConv (cocharAlg k c))).ofConv a).coeff n = _
    rw [← hx, convPost_ofConv_apply, laurentMap_coeff]
    rfl

theorem rationalIn_trivial : RationalIn F K (trivialCocharacter k (Spec[k] (k ⊗[F] A₀))) := by
  refine ⟨rationalCochar_iff.mpr ?_, (K.pointsSubgroup _).one_mem⟩
  have he : toConv (cocharAlg k (trivialCocharacter k (Spec[k] (k ⊗[F] A₀)))) = 1 := by
    apply (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := GmHopf k)).injective
    rw [map_one, mapMulEquiv_cocharAlg]
    rfl
  rw [he, map_one]
  exact one_mem _

theorem rationalWitness_top : RationalWitness F K ⊤ H := by
  exact ⟨_, rationalIn_trivial, (dynamicParabolic_trivial _ _).symm,
    by rw [dynamicLevi_trivial]; exact le_top⟩

/-- Scalar extension respects reversal, including over finite fields. -/
theorem cocharExt_neg (d₀ : Cocharacter F (Spec[F] A₀)) :
    cocharExt k d₀.neg = (cocharExt k d₀).neg := by
  have he : ((GmHopf.powAlgHom k (-1)).restrictScalars F).comp
        (laurentMap F (Algebra.ofId F k)) =
      (laurentMap F (Algebra.ofId F k)).comp (GmHopf.powAlgHom F (-1)) := by
    apply GmHopf.algHom_ext F
    have hT (i : ℤ) : laurentMap F (Algebra.ofId F k) (LaurentPolynomial.T i) =
        LaurentPolynomial.T i := by
      change laurentMap F (Algebra.ofId F k) (AddMonoidAlgebra.single i (1 : F)) = _
      rw [laurentMap, AddMonoidAlgebra.mapAlgHom_single, map_one]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hT, AlgHom.restrictScalars_apply,
      GmHopf.powAlgHom_T_one, GmHopf.powAlgHom_T_one, hT]
  symm
  apply cocharExt_unique
  intro a
  rw [cocharAlg_neg, cocharAlg_neg, AlgHom.comp_apply, AlgHom.comp_apply,
    cocharAlg_cocharExt_one_tmul]
  exact AlgHom.congr_fun he (cocharAlg F d₀ a)

theorem RationalIn.neg (hc : RationalIn F K c) : RationalIn F K c.neg := by
  refine ⟨?_, (K.exists_cocharacter_iff_hom_mem _).mp ?_⟩
  · obtain ⟨c₀, rfl⟩ := hc.1
    exact ⟨c₀.neg, cocharExt_neg _⟩
  · obtain ⟨d, rfl⟩ := hc.lift
    exact ⟨d.neg, K.cocharacter_neg k d⟩

theorem RationalPartner.symm (h : RationalPartner F K P Q) : RationalPartner F K Q P := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact ⟨c.neg, hc.neg, rfl, (congrArg (dynamicParabolic k (k ⊗[F] A₀))
    (Cocharacter.neg_involutive k c)).symm⟩

theorem RationalPartner.left (h : RationalPartner F K P Q) : IsRationalParabolic F K P := by
  obtain ⟨c, hc, rfl, -⟩ := h
  exact ⟨c, hc, rfl⟩

theorem RationalPartner.right (h : RationalPartner F K P Q) : IsRationalParabolic F K Q :=
  h.symm.left

theorem cocharEval_zpow {A : Type u} [CommRing A] [HopfAlgebra k A]
    (a : Cocharacter k (Spec[k] A)) (t : kˣ) (m : ℤ) :
    cocharEval (k := k) a (t ^ m) = cocharEval (k := k) a t ^ m :=
  map_zpow (⟨⟨cocharEval (k := k) a, cocharEval_one a⟩, cocharEval_mul a⟩ :
    kˣ →* WithConv (A →ₐ[k] k)) t m

variable [Infinite k]

/-- Integer combinations of rational cocharacters, whenever represented
by a cocharacter, are rational. No commutation assumption is needed here. -/
theorem RationalIn.combine (hc : RationalIn F K c) (hd : RationalIn F K d)
    {m n : ℤ} (h : ∀ t : kˣ, cocharEval (k := k) e t =
      cocharEval (k := k) c t ^ m * cocharEval (k := k) d t ^ n) :
    RationalIn F K e := by
  have he : toConv (cocharAlg k e) =
      toConv (cocharAlg k c) ^ m * toConv (cocharAlg k d) ^ n := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    have := infinite_units_of_infinite_field (k := k)
    apply laurent_ext_of_units
    intro t
    rw [evalUnitAlgHom_eq_laurentEvalT]
    rw [← convPost_ofConv_apply, ← convPost_ofConv_apply, map_mul, map_zpow, map_zpow]
    have hf (z : Cocharacter k (Spec[k] (k ⊗[F] A₀))) :
        convPost k (k ⊗[F] A₀) (laurentEvalT (k := k) k t) (toConv (cocharAlg k z)) =
          cocharEval (k := k) z t := by
      apply WithConv.ofConv_injective
      apply AlgHom.ext
      intro a
      rw [convPost_ofConv_apply, cocharEval_apply]
    simp only [hf]
    exact congrArg (fun x : WithConv ((k ⊗[F] A₀) →ₐ[k] k) => x.ofConv a) (h t)
  constructor
  · rw [rationalCochar_iff, he, map_mul, map_zpow, map_zpow]
    exact mul_mem (zpow_mem (rationalCochar_iff.mp hc.1) _)
      (zpow_mem (rationalCochar_iff.mp hd.1) _)
  · rw [← mapMulEquiv_cocharAlg, he, map_mul, map_zpow, map_zpow,
      mapMulEquiv_cocharAlg, mapMulEquiv_cocharAlg]
    exact mul_mem (zpow_mem hc.2 _) (zpow_mem hd.2 _)

end AlgebraicGeometry.GroupScheme

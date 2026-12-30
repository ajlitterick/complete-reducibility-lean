import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealStability

/-! # Testing cocharacters in a real form -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

variable {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A} {τ : CPoint A → CPoint A}
  {H P Q : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

theorem exists_push (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) (c : Cocharacter ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R))) :
    ∃ d : Cocharacter ℂ (Spec[ℂ] A), cocharPush e.toBialgHom d = c := by
  apply exists_cocharPush_of_ker e.toBialgHom e.surjective (I := ⊥)
  · exact (RingHom.injective_iff_ker_eq_bot _).mp e.injective
  · intro x hx
    rw [Ideal.mem_bot] at hx
    rw [hx, map_zero]

theorem identify_mem_parabolic (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) (d : Cocharacter ℂ (Spec[ℂ] A)) (x : CPoint A) :
    identify e x ∈ dynamicParabolic ℂ (ℂ ⊗[ℝ] R) (cocharPush e.toBialgHom d) ↔
      Spec.mapMulEquiv x ∈ dynamicParabolic ℂ A d := by
  rw [identify_apply, mem_dynamicParabolic_mapMulEquiv_iff, mem_dynamicParabolic_mapMulEquiv_iff,
    kPointsPullHom_mem_parSubgroup_cocharPush_iff _ e.surjective]

theorem identify_mem_levi (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) (d : Cocharacter ℂ (Spec[ℂ] A)) (x : CPoint A) :
    identify e x ∈ dynamicLevi ℂ (ℂ ⊗[ℝ] R) (cocharPush e.toBialgHom d) ↔
      Spec.mapMulEquiv x ∈ dynamicLevi ℂ A d := by
  rw [identify_apply, mem_dynamicLevi_mapMulEquiv_iff, mem_dynamicLevi_mapMulEquiv_iff,
    kPointsPullHom_mem_leviSubgroup_cocharPush_iff _ e.surjective]

theorem conj_laurent_eval {t : ℂˣ} (ht : conj (t : ℂ) = (t : ℂ)) (f : GmHopf ℝ) :
    conj (laurentEvalT ℂ t (laurentMap ℝ (Algebra.ofId ℝ ℂ) f)) =
      laurentEvalT ℂ t (laurentMap ℝ (Algebra.ofId ℝ ℂ) f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single n x =>
    have h : laurentMap ℝ (Algebra.ofId ℝ ℂ) (AddMonoidAlgebra.single n x) =
        AddMonoidAlgebra.single n (x : ℂ) := AddMonoidAlgebra.mapAlgHom_single _ _ _
    rw [h, laurentEvalT_single, smul_eq_mul, map_mul, map_zpow₀, ht, Complex.conj_ofReal]

theorem fixed_eval (ht : ∀ x, Paired e.toBialgHom x (τ x)) {d : Cocharacter ℂ (Spec[ℂ] A)}
    (hd : RationalCochar (k := ℂ) (A₀ := R) ℝ (cocharPush e.toBialgHom d))
    {t : ℂˣ} (h : conj (t : ℂ) = (t : ℂ)) :
    τ (cocharEval (k := ℂ) d t) = cocharEval (k := ℂ) d t := by
  obtain ⟨c₀, he⟩ := hd
  apply eq_of_real_values e
  intro a
  refine (ht _ a).trans ?_
  change conj ((cocharEval (k := ℂ) d t).ofConv (e.toBialgHom (1 ⊗ₜ[ℝ] a))) =
    (cocharEval (k := ℂ) d t).ofConv (e.toBialgHom (1 ⊗ₜ[ℝ] a))
  rw [cocharEval_apply, ← cocharAlg_cocharPush, ← he, cocharAlg_cocharExt_one_tmul]
  exact conj_laurent_eval h _

theorem reductive_model [Algebra.FiniteType ℝ R] (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A)
    (hG : IsReductive ℂ (Spec[ℂ] A)) : IsReductive ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R)) := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  have : _root_.IsReduced (ℂ ⊗[ℝ] R) :=
    isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective
  exact isReductive_of_bialgEquiv e hG

end AlgebraicGeometry.GroupScheme.RealForm

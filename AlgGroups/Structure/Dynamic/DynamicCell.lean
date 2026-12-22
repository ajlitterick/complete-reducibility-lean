import AlgGroups.Structure.Dynamic.DynamicSmooth
import AlgGroups.Structure.ToriRigidity
import AlgGroups.Foundations.Lie.Finite
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Smooth Dimension, Connectedness, Open Cell, and Torus Centralizers

This module completes the structure theory of dynamic subgroups `P_G(c)`, `L_G(c)`, `U_G(c)` and
centralizers of diagonalizable subgroups/tori over an algebraically closed field `k = k̄`:

1. **Smooth dimension equals tangent space dimension (`algDim_eq_finrank_pointDerivation`)**:
   * Every `SubmersivePresentation k B ι σ` of relative dimension `n` yields a relative-dimension-`0`
     submersive presentation (hence étale, flat, and generically finite) over `MvPolynomial τ k`
     with `|τ| = n`, proving `algDim B = n = rank Ω[B/k]`.
   * For any reduced finite-type commutative Hopf algebra `A` over `k = k̄`,
     `algDim A = Module.finrank k (PointDerivation k A)` (`algDim_eq_finrank_pointDerivation`).
2. **Scheme-theoretic centralizers of diagonalizable subgroup schemes**:
   * `centralizerIdeal_eq_diagCentralizerIdeal`: if `A ⧸ J ≃ₐc[k] DiagHopf k M`, then
     `centralizerIdeal k A J = diagCentralizerIdeal k A φ`, so `C_G(H)` is smooth and reduced.
3. **Connectedness and unipotence of `U_G(c)`**:
   * `isDomain_dynamicUnipotent`: `A ⧸ dynamicUnipotentIdeal k A c` is an integral domain.
   * `isUnipotent_dynamicUnipotent`: `U_G(c)` is a unipotent algebraic group.
4. **Lie algebra weight decomposition**:
   * `PointDerivation k A ≃ₗ[k] PointDerivation k (A ⧸ I_{U(-c)}) × PointDerivation k (A ⧸ I_L) × PointDerivation k (A ⧸ I_{U(c)})`.
   * `algDim U_G(-c) + algDim L_G(c) + algDim U_G(c) = algDim G`.
5. **The open cell and connectedness of `L_G(c)` and `P_G(c)`**:
   * `isDomain_dynamicLevi` and `isDomain_dynamicParabolic` for connected smooth affine `G`.
6. **Torus centralizers equal dynamic Levis**:
   * `exists_cochar_centralizer_splitTorus_eq_dynamicLevi`: for any split torus `S ≤ G`, there is a
     cocharacter `c` of `S` with `centralizerIdeal k A J = dynamicLeviIdeal k A c`.
   * `isDomain_centralizer_of_isTorus`: `C_G(S)` is smooth, reduced, and connected.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.GroupScheme
open scoped TensorProduct KaehlerDifferential

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Section 1: Smooth Dimension Equals Tangent Space Dimension -/

section SmoothDimension

/-- Given a `SubmersivePresentation k B ι σ`, re-presenting `B` over the polynomial ring
`P₀ = MvPolynomial {i : ι // i ∉ Set.range P.map} k` (via `X j ↦ P.val j.1`) gives a
`SubmersivePresentation P₀ B σ σ` of relative dimension `0`, hence `B` is standard smooth of
relative dimension `0` (and thus étale) over `P₀`. -/
theorem isStandardSmoothOfRelativeDimension_zero_over_mvPolynomial
    {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    {ι σ : Type} [Finite ι] [Finite σ]
    (P : Algebra.SubmersivePresentation k B ι σ) :
    let τ := { i : ι // i ∉ Set.range P.map }
    letI : Algebra (MvPolynomial τ k) B :=
      (MvPolynomial.aeval (fun j : τ => P.val j.1)).toRingHom.toAlgebra
    Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial τ k) B := by
  classical
  intro τ
  let ψ : MvPolynomial τ k →ₐ[k] B := MvPolynomial.aeval (fun j : τ => P.val j.1)
  let _ : Algebra (MvPolynomial τ k) B := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower k (MvPolynomial τ k) B :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap k B r = ψ (MvPolynomial.C r)
      exact (MvPolynomial.aeval_C _ r).symm)
  -- Equivalence `e : ι ≃ σ ⊕ τ` splitting `ι` into `range P.map` and its complement `τ`.
  let e : ι ≃ σ ⊕ τ :=
    { toFun := fun i => if h : i ∈ Set.range P.map then Sum.inl h.choose else Sum.inr ⟨i, h⟩
      invFun := Sum.elim P.map Subtype.val
      left_inv := fun i => by
        dsimp only
        split_ifs with h
        · exact h.choose_spec
        · rfl
      right_inv := fun x => by
        cases x with
        | inl s =>
          dsimp only [Sum.elim_inl]
          split_ifs with h
          · exact congrArg Sum.inl (P.map_inj h.choose_spec)
          · exact absurd ⟨s, rfl⟩ h
        | inr j =>
          dsimp only [Sum.elim_inr]
          split_ifs with h
          · exact absurd h j.2
          · rfl }
  have he_map : ∀ s : σ, e (P.map s) = Sum.inl s := fun s => e.apply_symm_apply (Sum.inl s)
  have he_compl : ∀ j : τ, e j.1 = Sum.inr j := fun j => e.apply_symm_apply (Sum.inr j)
  -- Isomorphism `Φ : MvPolynomial ι k ≃ₐ[k] MvPolynomial σ (MvPolynomial τ k)`.
  let Φ : MvPolynomial ι k ≃ₐ[k] MvPolynomial σ (MvPolynomial τ k) :=
    (MvPolynomial.renameEquiv k e).trans (MvPolynomial.sumAlgEquiv k σ τ)
  -- Compatibility of `aeval` with `Φ`:
  let valQ : σ → B := fun s => P.val (P.map s)
  have haeval_Q : ∀ f : MvPolynomial ι k,
      MvPolynomial.aeval (R := MvPolynomial τ k) valQ (Φ f) = MvPolynomial.aeval P.val f := by
    have hhom : ((MvPolynomial.aeval (R := MvPolynomial τ k) valQ).restrictScalars k).comp Φ.toAlgHom =
        MvPolynomial.aeval P.val := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X]
      change MvPolynomial.aeval valQ
        (MvPolynomial.sumAlgEquiv k σ τ (MvPolynomial.rename e (MvPolynomial.X i))) = P.val i
      rw [MvPolynomial.rename_X]
      by_cases h : i ∈ Set.range P.map
      · obtain ⟨s, rfl⟩ := h
        rw [he_map s, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.aeval_X]
      · let j : τ := ⟨i, h⟩
        change MvPolynomial.aeval valQ (MvPolynomial.sumAlgEquiv k σ τ (MvPolynomial.X (e j.1))) = P.val j.1
        rw [he_compl j, MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.aeval_C]
        change ψ (MvPolynomial.X j) = P.val j.1
        exact MvPolynomial.aeval_X _ j
    intro f
    exact AlgHom.congr_fun hhom f
  -- Partial derivatives commute with `Φ`:
  have hpderiv_Φ : ∀ (s : σ) (f : MvPolynomial ι k),
      MvPolynomial.pderiv s (Φ f) = Φ (MvPolynomial.pderiv (P.map s) f) := by
    intro s f
    dsimp only [Φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
    rw [MvPolynomial.pderiv_sumAlgEquiv]
    congr 1
    rw [← he_map s]
    exact MvPolynomial.pderiv_rename e.injective (P.map s) f
  -- Build the `PreSubmersivePresentation (MvPolynomial τ k) B σ σ`:
  let Qgen : Algebra.Generators (MvPolynomial τ k) B σ :=
    { val := valQ
      σ' := fun b => Φ (P.σ' b)
      aeval_val_σ' := fun b => by rw [haeval_Q, P.aeval_val_σ'] }
  let Qpres : Algebra.Presentation (MvPolynomial τ k) B σ σ :=
    { toGenerators := Qgen
      relation := fun r => Φ (P.relation r)
      span_range_relation_eq_ker := by
        have hker : Qgen.ker = Ideal.map Φ.toRingHom P.ker := by
          ext x
          rw [Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
          constructor
          · intro hx
            have hsymm : Φ.symm x ∈ P.ker := by
              rw [Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
              change MvPolynomial.aeval P.val (Φ.symm x) = 0
              rw [← haeval_Q, AlgEquiv.apply_symm_apply]
              exact hx
            have hx_eq : x = Φ (Φ.symm x) := (AlgEquiv.apply_symm_apply Φ x).symm
            rw [hx_eq]
            exact Ideal.mem_map_of_mem _ hsymm
          · intro hx
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
            · rintro _ ⟨y, hy, rfl⟩
              change MvPolynomial.aeval valQ (Φ y) = 0
              rw [haeval_Q]
              rw [Algebra.Generators.ker_eq_ker_aeval_val] at hy
              exact hy
            · exact map_zero _
            · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
            · intro c _ _ hb; rw [smul_eq_mul, map_mul, hb, mul_zero]
        rw [hker, ← P.span_range_relation_eq_ker, Ideal.map_span, ← Set.range_comp]
        rfl }
  let Qpre : Algebra.PreSubmersivePresentation (MvPolynomial τ k) B σ σ :=
    { toPresentation := Qpres
      map := id
      map_inj := Function.injective_id }
  -- Check `Qpre.aevalDifferential = P.aevalDifferential`, hence `Qpre.jacobian = P.jacobian`!
  have hdiff : Qpre.aevalDifferential = P.aevalDifferential := by
    have _ : Fintype σ := Fintype.ofFinite σ
    apply (Pi.basisFun B σ).ext; intro i
    ext j
    simp only [Pi.basisFun_apply]
    rw [Qpre.aevalDifferential_single, P.aevalDifferential_single]
    change MvPolynomial.aeval valQ (MvPolynomial.pderiv j (Φ (P.relation i))) =
      MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map j) (P.relation i))
    rw [hpderiv_Φ j (P.relation i), haeval_Q]
  have hjac : Qpre.jacobian = P.jacobian := by
    rw [Qpre.jacobian_eq_det_aevalDifferential, P.jacobian_eq_det_aevalDifferential, hdiff]
  let Q : Algebra.SubmersivePresentation (MvPolynomial τ k) B σ σ :=
    { toPreSubmersivePresentation := Qpre
      jacobian_isUnit := hjac.symm ▸ P.jacobian_isUnit }
  exact Q.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

/-- For an integral domain `B` of finite type over an algebraically closed field `k` that is
standard smooth of relative dimension `n`, we have `algDim B = n`. -/
theorem algDim_eq_of_isStandardSmoothOfRelativeDimension
    {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k B] :
    algDim B = n := by
  classical
  obtain ⟨ι, σ, hσfin, hιfin, P, hPdim⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := n) (R := k) (S := B)
  have _ : Finite ι := hιfin
  have _ : Finite σ := hσfin
  let τ := { i : ι // i ∉ Set.range P.map }
  have _ : Finite τ := Subtype.finite
  let _ : Fintype τ := Fintype.ofFinite τ
  let P₀ := MvPolynomial τ k
  let ψ : P₀ →ₐ[k] B := MvPolynomial.aeval (fun j : τ => P.val j.1)
  let _ : Algebra P₀ B := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower k P₀ B :=
    IsScalarTower.of_algebraMap_eq (fun r => (MvPolynomial.aeval_C _ r).symm)
  -- `Nat.card τ = n`!
  have hcard_τ : Fintype.card τ = n := by
    let e : ι ≃ σ ⊕ τ :=
      { toFun := fun i => if h : i ∈ Set.range P.map then Sum.inl h.choose else Sum.inr ⟨i, h⟩
        invFun := Sum.elim P.map Subtype.val
        left_inv := fun i => by
          dsimp only
          split_ifs with h
          · exact h.choose_spec
          · rfl
        right_inv := fun x => by
          cases x with
          | inl s =>
            dsimp only [Sum.elim_inl]
            split_ifs with h
            · exact congrArg Sum.inl (P.map_inj h.choose_spec)
            · exact absurd ⟨s, rfl⟩ h
          | inr j =>
            dsimp only [Sum.elim_inr]
            split_ifs with h
            · exact absurd h j.2
            · rfl }
    have hsum : Nat.card ι = Nat.card σ + Nat.card τ := by
      rw [Nat.card_congr e, Nat.card_sum]
    have hdim : P.dimension = Nat.card ι - Nat.card σ := rfl
    rw [← Nat.card_eq_fintype_card]
    omega
  -- `B` is standard smooth of rel dim 0 over `P₀`, hence étale and flat!
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 P₀ B :=
    isStandardSmoothOfRelativeDimension_zero_over_mvPolynomial P
  have _ : Algebra.Etale P₀ B := inferInstance
  have _ : Algebra.Smooth P₀ B := inferInstance
  have _ : Module.Flat P₀ B := Algebra.Smooth.flat P₀ B
  -- Step 1: `algebraMap P₀ B` is injective (flat map from a domain to a nonzero domain!).
  have hψ_inj : Function.Injective (algebraMap P₀ B) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hmul_inj : Function.Injective (LinearMap.mulLeft P₀ x) := fun a b hab =>
      mul_left_cancel₀ hx0 hab
    have hten_inj := Module.Flat.lTensor_preserves_injective_linearMap (M := B) _ hmul_inj
    have h0 : (LinearMap.mulLeft P₀ x).lTensor B ((1 : B) ⊗ₜ[P₀] (1 : P₀)) =
        (LinearMap.mulLeft P₀ x).lTensor B (0 : B ⊗[P₀] P₀) := by
      rw [map_zero, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
        ← smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hx,
        TensorProduct.zero_tmul]
    have h10 : ((1 : B) ⊗ₜ[P₀] (1 : P₀)) = 0 := hten_inj h0
    have h1 : (TensorProduct.rid P₀ B) ((1 : B) ⊗ₜ[P₀] (1 : P₀)) = 0 := by rw [h10, map_zero]
    simp only [TensorProduct.rid_tmul, one_smul] at h1
    exact one_ne_zero h1
  -- Step 2: Base change to `K := FractionRing P₀` is étale, hence finite over `K`!
  let K := FractionRing P₀
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 K (K ⊗[P₀] B) := inferInstance
  have _ : Algebra.Etale K (K ⊗[P₀] B) := inferInstance
  have _ : Module.Finite K (K ⊗[P₀] B) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[P₀] B)
  -- The inclusion `B → K ⊗[P₀] B` is injective by flatness of `B` over `P₀`!
  have hinc_inj : Function.Injective (Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B)) := by
    have hinjK : Function.Injective (Algebra.linearMap P₀ K) := IsFractionRing.injective P₀ K
    have hr := Module.Flat.rTensor_preserves_injective_linearMap (M := B) _ hinjK
    intro b₁ b₂ hb
    have h1 : (Algebra.linearMap P₀ K).rTensor B ((1 : P₀) ⊗ₜ[P₀] b₁) =
        (Algebra.linearMap P₀ K).rTensor B ((1 : P₀) ⊗ₜ[P₀] b₂) := by
      simpa [LinearMap.rTensor_tmul] using hb
    have h2 := congrArg (TensorProduct.lid P₀ B) (hr h1)
    simpa using h2
  -- Step 3: Clear denominators of monic polynomials over `K` for a finite `k`-generating set of `B`!
  obtain ⟨S, hSgen⟩ := ‹Algebra.FiniteType k B›.out
  have hint_elem : ∀ b : B, ∃ p : Polynomial K, p.Monic ∧
      Polynomial.aeval (Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) b) p = 0 :=
    fun b => Algebra.IsIntegral.isIntegral (R := K)
      (Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) b)
  choose p hp_monic hp_eval using hint_elem
  have hcoeff_frac : ∀ (b : B) (i : ℕ), ∃ (num : P₀) (den : nonZeroDivisors P₀),
      (p b).coeff i = IsLocalization.mk' K num den := fun b i => by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P₀) ((p b).coeff i)
    exact ⟨num, den, h.symm⟩
  choose num den hcoeff_eq using hcoeff_frac
  let g : P₀ := ∏ b ∈ S, ∏ i ∈ Finset.range (p b).natDegree, (den b i).1
  have hg_ne : g ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro b _
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    exact nonZeroDivisors.ne_zero (den b i).2
  have hψg_ne : algebraMap P₀ B g ≠ 0 := fun h => hg_ne (hψ_inj (h.trans (map_zero _).symm))
  -- Localization away from `g` and `algebraMap P₀ B g`:
  let P₀g := Localization.Away g
  let Bg := Localization.Away (algebraMap P₀ B g)
  let ψg : P₀g →+* Bg := Localization.awayMap (algebraMap P₀ B) g
  have hψg_inj : Function.Injective ψg := by
    intro x y hxy
    obtain ⟨a₁, ⟨s₁, m₁, hm₁⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) x
    obtain ⟨a₂, ⟨s₂, m₂, hm₂⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) y
    simp only [ψg, IsLocalization.Away.map, IsLocalization.map_mk'] at hxy
    rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap P₀ B g))] at hxy
    obtain ⟨⟨t, r, hr⟩, heq⟩ := hxy
    rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers g)]
    refine ⟨⟨g ^ r, r, rfl⟩, hψ_inj ?_⟩
    simp only [map_mul, map_pow]
    simpa [hr, map_mul, mul_comm, mul_left_comm, mul_assoc] using heq
  -- Canonical injective map `Bg → K ⊗[P₀] B`!
  have hunit_Kg : IsUnit ((Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B)) (algebraMap P₀ B g)) := by
    have heq : Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) (algebraMap P₀ B g) =
        algebraMap P₀ K g ⊗ₜ[P₀] (1 : B) := by
      change (1 : K) ⊗ₜ[P₀] (algebraMap P₀ B g) = algebraMap P₀ K g ⊗ₜ[P₀] (1 : B)
      rw [← mul_one (algebraMap P₀ B g), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul (R := P₀) g (1 : K) (1 : B), Algebra.smul_def, mul_one]
    rw [heq]
    have hKunit : IsUnit (algebraMap P₀ K g) :=
      IsUnit.mk0 _ (fun h => hg_ne (IsFractionRing.injective P₀ K (h.trans (map_zero _).symm)))
    exact hKunit.map (Algebra.TensorProduct.includeLeft (R := P₀) (S := P₀) (A := K) (B := B)).toMonoidHom
  let ιBg : Bg →+* K ⊗[P₀] B :=
    IsLocalization.Away.lift (algebraMap P₀ B g) hunit_Kg
  have hιBg_inj : Function.Injective ιBg := by
    intro x y hxy
    obtain ⟨a₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap P₀ B g)) x
    obtain ⟨a₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap P₀ B g)) y
    have hlift_mk : ∀ (a : B) (s : Submonoid.powers (algebraMap P₀ B g)),
        ιBg (IsLocalization.mk' Bg a s) *
          Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) s.1 =
        Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) a := fun a s => by
      have h1 := congrArg ιBg (IsLocalization.mk'_spec' Bg a s)
      rw [map_mul] at h1
      simpa [ιBg, IsLocalization.Away.lift_eq, mul_comm] using h1
    have hm := congrArg (· * (Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) s₁.1 *
      Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) s₂.1)) hxy
    have hl : Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) (a₁ * s₂.1) =
        Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) (a₂ * s₁.1) := by
      have h1 := hlift_mk a₁ s₁
      have h2 := hlift_mk a₂ s₂
      rw [map_mul, map_mul]
      calc Algebra.TensorProduct.includeRight a₁ * Algebra.TensorProduct.includeRight s₂.1
          = (ιBg (IsLocalization.mk' Bg a₁ s₁) * Algebra.TensorProduct.includeRight s₁.1) *
              Algebra.TensorProduct.includeRight s₂.1 := by rw [h1]
        _ = ιBg (IsLocalization.mk' Bg a₁ s₁) *
              (Algebra.TensorProduct.includeRight s₁.1 * Algebra.TensorProduct.includeRight s₂.1) := mul_assoc _ _ _
        _ = ιBg (IsLocalization.mk' Bg a₂ s₂) *
              (Algebra.TensorProduct.includeRight s₁.1 * Algebra.TensorProduct.includeRight s₂.1) := hm
        _ = (ιBg (IsLocalization.mk' Bg a₂ s₂) * Algebra.TensorProduct.includeRight s₂.1) *
              Algebra.TensorProduct.includeRight s₁.1 := by ring
        _ = Algebra.TensorProduct.includeRight a₂ * Algebra.TensorProduct.includeRight s₁.1 := by rw [h2]
    have ha := hinc_inj hl
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap B Bg) (by simpa [mul_comm] using ha)
  -- Canonical map `P₀g → K` compatible with `ψg` and `ιBg`:
  let ιP₀g : P₀g →+* K :=
    IsLocalization.Away.lift g
      (IsUnit.mk0 _ (fun h => hg_ne (IsFractionRing.injective P₀ K (h.trans (map_zero _).symm))))
  have hcomm_K : ιBg.comp ψg = (Algebra.TensorProduct.includeLeft (R := P₀) (S := P₀) (A := K) (B := B)).toRingHom.comp ιP₀g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    apply RingHom.ext; intro x
    simp only [RingHom.comp_apply, ψg, IsLocalization.Away.map,
      IsLocalization.map_eq, ιBg, ιP₀g, IsLocalization.Away.lift_eq]
    rw [IsLocalization.Away.lift_eq]
    change (1 : K) ⊗ₜ[P₀] (algebraMap P₀ B x) = algebraMap P₀ K x ⊗ₜ[P₀] (1 : B)
    rw [← mul_one (algebraMap P₀ B x), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul (R := P₀) x (1 : K) (1 : B), Algebra.smul_def, mul_one]
  -- Step 4: `ψg : P₀g →+* Bg` is integral!
  let _ : Algebra P₀g Bg := ψg.toAlgebra
  have hψg_int : ψg.IsIntegral := by
    -- Show the integral closure of `P₀g` in `Bg` is `⊤`:
    suffices htop : integralClosure P₀g Bg = ⊤ by
      intro x
      have hx : x ∈ integralClosure P₀g Bg := htop.symm ▸ trivial
      exact hx
    rw [eq_top_iff]
    intro x _
    obtain ⟨b, ⟨_, m, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap P₀ B g)) x
    -- `mk' b (g^m) = (algebraMap B Bg b) * (algebraMap P₀g Bg (mk' 1 (g^m)))`!
    have hsplit : IsLocalization.mk' (M := Submonoid.powers (algebraMap P₀ B g)) Bg b
          ⟨algebraMap P₀ B g ^ m, m, rfl⟩ =
        algebraMap B Bg b * algebraMap P₀g Bg
          (IsLocalization.mk' (M := Submonoid.powers g) P₀g 1 ⟨g ^ m, m, rfl⟩) := by
      change IsLocalization.mk' (M := Submonoid.powers (algebraMap P₀ B g)) Bg b
          ⟨algebraMap P₀ B g ^ m, m, rfl⟩ =
        algebraMap B Bg b * ψg (IsLocalization.mk' (M := Submonoid.powers g) P₀g 1 ⟨g ^ m, m, rfl⟩)
      simp only [ψg, IsLocalization.Away.map, IsLocalization.map_mk', map_one]
      rw [← IsLocalization.mk'_one (M := Submonoid.powers (algebraMap P₀ B g)) Bg b,
        ← IsLocalization.mk'_mul, mul_one]
      congr 1; ext; simp
    rw [hsplit]
    refine Subalgebra.mul_mem _ ?_ (algebraMap_mem _ _)
    -- Now show `algebraMap B Bg b ∈ integralClosure P₀g Bg` for ALL `b : B` using `hSgen`!
    have _ : IsScalarTower k P₀g Bg := IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap k Bg r = ψg (algebraMap k P₀g r)
      rw [IsScalarTower.algebraMap_apply k P₀ P₀g, IsScalarTower.algebraMap_apply k B Bg,
        IsScalarTower.algebraMap_apply k P₀ B]
      simp only [ψg, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl)
    have hsub : Algebra.adjoin k (S : Set B) ≤
        ((integralClosure P₀g Bg).restrictScalars k).comap
          (IsScalarTower.toAlgHom k B Bg) := by
      rw [Algebra.adjoin_le_iff]
      intro b hb
      change _root_.IsIntegral P₀g (algebraMap B Bg b)
      -- Every `den b i` divides `g`, so `den b i` is a unit in `P₀g`!
      have hden_unit : ∀ i ∈ Finset.range (p b).natDegree,
          IsUnit (algebraMap P₀ P₀g (den b i).1) := fun i hi => by
        have hdvd : (den b i).1 ∣ g :=
          dvd_trans
            (Finset.dvd_prod_of_mem (fun j : ℕ => (den b j).1) hi)
            (Finset.dvd_prod_of_mem (fun y : B => ∏ j ∈ Finset.range (p y).natDegree, (den y j).1) hb)
        obtain ⟨q, hq⟩ := hdvd
        have hgunit : IsUnit (algebraMap P₀ P₀g g) := IsLocalization.Away.algebraMap_isUnit g
        have hmul : algebraMap P₀ P₀g g = algebraMap P₀ P₀g (den b i).1 * algebraMap P₀ P₀g q := by
          rw [← map_mul, ← hq]
        rw [hmul] at hgunit
        exact isUnit_of_mul_isUnit_left hgunit
      -- Construct a monic polynomial `q : Polynomial P₀g` mapping to `p b` under `ιP₀g`!
      let q : Polynomial P₀g :=
        Polynomial.X ^ (p b).natDegree +
          ∑ i ∈ Finset.range (p b).natDegree,
            Polynomial.C (algebraMap P₀ P₀g (num b i) *
              (if hi : i ∈ Finset.range (p b).natDegree then (hden_unit i hi).unit⁻¹.1 else 0)) *
              Polynomial.X ^ i
      have hq_monic : q.Monic := by
        apply Polynomial.monic_X_pow_add
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        have hi' : i < (p b).natDegree := Finset.mem_range.mp hi
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i _) (WithBot.coe_lt_coe.mpr hi')
      have hsum_coeff : ∀ (t : Finset ℕ) (f : ℕ → Polynomial P₀g) (r : ℕ),
          (∑ j ∈ t, f j).coeff r = ∑ j ∈ t, (f j).coeff r := by
        intro t f r
        induction t using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
      have hq_map : q.map ιP₀g = p b := by
        ext i
        rw [Polynomial.coeff_map]
        by_cases hlt : i < (p b).natDegree
        · have hi : i ∈ Finset.range (p b).natDegree := Finset.mem_range.mpr hlt
          dsimp only [q]
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
            ite_eq_right (fun h => absurd h (ne_of_lt hlt)), zero_add, hsum_coeff]
          simp_rw [Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single i
            (fun j _ hji => ite_eq_right (fun h => absurd h (Ne.symm hji)))
            (fun h => absurd hi h)]
          simp only [↓reduceIte, hi, ↓reduceDIte, map_mul]
          have hinv : ιP₀g (hden_unit i hi).unit⁻¹.1 * algebraMap P₀ K (den b i).1 = 1 := by
            have h1 : ιP₀g ((hden_unit i hi).unit⁻¹.1 * algebraMap P₀ P₀g (den b i).1) = 1 := by
              rw [IsUnit.val_inv_mul, map_one]
            rw [map_mul] at h1
            have h2 : ιP₀g (algebraMap P₀ P₀g (den b i).1) = algebraMap P₀ K (den b i).1 :=
              IsLocalization.Away.lift_eq g _ (den b i).1
            rwa [h2] at h1
          rw [hcoeff_eq b i]
          have hden_ne : algebraMap P₀ K (den b i).1 ≠ 0 :=
            fun h => nonZeroDivisors.ne_zero (den b i).2 (IsFractionRing.injective P₀ K (h.trans (map_zero _).symm))
          apply mul_right_cancel₀ hden_ne
          rw [mul_assoc, hinv, mul_one, mul_comm (IsLocalization.mk' K (num b i) (den b i)),
            IsLocalization.mk'_spec']
          simp [ιP₀g, IsLocalization.Away.lift_eq]
        · by_cases heq : i = (p b).natDegree
          · subst heq
            rw [(hp_monic b).coeff_natDegree]
            dsimp only [q]
            rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, hsum_coeff]
            simp_rw [Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_eq_zero (fun j hj =>
              ite_eq_right (fun h => absurd h (ne_of_gt (Finset.mem_range.mp hj)))),
              add_zero, map_one]
          · have hgt : (p b).natDegree < i := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            dsimp only [q]
            rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
              ite_eq_right (fun h => absurd h (ne_of_gt hgt)), zero_add, hsum_coeff]
            simp_rw [Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_eq_zero (fun j hj =>
              ite_eq_right (fun h => by have := Finset.mem_range.mp hj; omega)),
              map_zero]
      refine ⟨q, hq_monic, ?_⟩
      apply hιBg_inj
      rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum]
      have hev : ∀ i, ιBg (algebraMap P₀g Bg (q.coeff i) * (algebraMap B Bg b) ^ i) =
          (p b).coeff i • (Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) b) ^ i := fun i => by
        rw [map_mul, map_pow]
        have h1 : ιBg (algebraMap P₀g Bg (q.coeff i)) =
            Algebra.TensorProduct.includeLeft (R := P₀) (S := P₀) (A := K) (B := B) (ιP₀g (q.coeff i)) :=
          RingHom.congr_fun hcomm_K (q.coeff i)
        have h2 : ιBg (algebraMap B Bg b) =
            Algebra.TensorProduct.includeRight (R := P₀) (A := K) (B := B) b := by
          simp [ιBg, IsLocalization.Away.lift_eq]
        rw [h1, h2, ← Polynomial.coeff_map, hq_map]
        exact (Algebra.smul_def _ _).symm
      simp_rw [hev]
      have hdeg : q.natDegree = (p b).natDegree := by
        rw [← hq_map, hq_monic.natDegree_map ιP₀g]
      rw [hdeg, ← Polynomial.aeval_eq_sum_range, hp_eval b]
    exact hsub (hSgen.symm ▸ Algebra.mem_top)
  -- Step 5: Compute `algDim B = algDim Bg = algDim P₀g = algDim P₀ = Fintype.card τ = n`!
  have _ : Algebra.FiniteType P₀ P₀g := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) P₀g
  have _ : Algebra.FiniteType k P₀g := Algebra.FiniteType.trans (R := k) (S := P₀) (A := P₀g) inferInstance inferInstance
  have _ : Algebra.FiniteType B Bg := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap P₀ B g)) Bg
  have _ : Algebra.FiniteType k Bg := Algebra.FiniteType.trans (R := k) (S := B) (A := Bg) inferInstance inferInstance
  have _ : Nontrivial P₀g := nontrivial_localization_away hg_ne
  have _ : Nontrivial Bg := nontrivial_localization_away hψg_ne
  have hdim_eq : algDim Bg = algDim P₀g := by
    rw [algDim_eq_iff (k := k), ringKrullDim_eq_of_ringHom_isIntegral ψg hψg_inj hψg_int,
      ringKrullDim_eq_algDim (k := k)]
  have hdim_P₀ : algDim P₀ = Fintype.card τ := by
    let eτ : MvPolynomial τ k ≃+* MvPolynomial (Fin (Fintype.card τ)) k :=
      (MvPolynomial.renameEquiv k (Fintype.equivFin τ)).toRingEquiv
    rw [algDim_eq_of_ringEquiv eτ, algDim_mvPolynomial]
  rw [← algDim_localization_away (k := k) hψg_ne, hdim_eq,
    algDim_localization_away (k := k) hg_ne, hdim_P₀, hcard_τ]

/-- For a smooth finite-type integral domain `A` over `k` equipped with a `k`-algebra augmentation
`ε : A →ₐ[k] k`, `Derivation k A k` (with `A` acting on `k` via `ε`) has `k`-dimension `algDim A`! -/
theorem finrank_derivation_eq_algDim_of_isDomain
    {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra.Smooth k A]
    (ε : A →ₐ[k] k) :
    letI : Algebra A k := ε.toRingHom.toAlgebra
    letI : IsScalarTower k A k :=
      IsScalarTower.of_algebraMap_eq (fun r => (ε.commutes r).symm)
    Module.Finite k (Derivation k A k) ∧
      Module.finrank k (Derivation k A k) = algDim A := by
  let _ : Algebra A k := ε.toRingHom.toAlgebra
  have _ : IsScalarTower k A k :=
    IsScalarTower.of_algebraMap_eq (fun r => (ε.commutes r).symm)
  -- `m = ker ε` is maximal, hence prime; find `f ∉ m` such that `B := Localization.Away f` is standard smooth!
  let m : Ideal A := RingHom.ker ε.toRingHom
  have hm_max : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ε.toRingHom (fun c => ⟨algebraMap k A c, ε.commutes c⟩)
  have _ : m.IsPrime := hm_max.isPrime
  have _ : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have _ : Algebra.IsSmoothAt k m := inferInstance
  obtain ⟨f, hf_notMem, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k m
  have hf_ne : f ≠ 0 := fun h => hf_notMem (h ▸ m.zero_mem)
  have hεf_ne : ε f ≠ 0 := hf_notMem
  let B := Localization.Away f
  have _ : Algebra.IsStandardSmooth k B := hstd
  have _ : IsDomain B := IsLocalization.isDomain_localization (M := Submonoid.powers f)
    (fun x hx => by
      obtain ⟨r, rfl⟩ := hx
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero r hf_ne))
  have _ : Algebra.FiniteType A B := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers f) B
  have _ : Algebra.FiniteType k B := Algebra.FiniteType.trans (R := k) (S := A) (A := B) inferInstance inferInstance
  let n : ℕ := Algebra.IsStandardSmooth.relativeDimension k B
  have _ : Algebra.IsStandardSmoothOfRelativeDimension n k B := by
    rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
    obtain ⟨ι, σ, hσfin, hιfin, ⟨P⟩⟩ := hstd.out
    have hPdim : P.dimension = n := by
      have _ := hstd.out.choose_spec.choose_spec.choose
      have _ := hstd.out.choose_spec.choose_spec.choose_spec.1
      have h1 : Module.rank B Ω[B⁄k] = P.dimension := P.rank_kaehlerDifferential
      have h2 : Module.rank B Ω[B⁄k] = (hstd.out.choose_spec.choose_spec.choose_spec.2.some).dimension :=
        (hstd.out.choose_spec.choose_spec.choose_spec.2.some).rank_kaehlerDifferential
      exact Nat.cast_injective (R := Cardinal) (h1.symm.trans h2)
    rw [P.rank_kaehlerDifferential, hPdim]
  -- Lift `ε : A →ₐ[k] k` to `εB : B →ₐ[k] k`!
  let εB : B →ₐ[k] k :=
    { toRingHom := IsLocalization.Away.lift f (IsUnit.mk0 (ε f) hεf_ne)
      commutes' := fun r => by
        change IsLocalization.Away.lift f (IsUnit.mk0 (ε f) hεf_ne) (algebraMap A B (algebraMap k A r)) = r
        rw [IsLocalization.Away.lift_eq]
        exact ε.commutes r }
  have hεB_alg : ∀ a : A, εB (algebraMap A B a) = ε a := fun a =>
    IsLocalization.Away.lift_eq f (IsUnit.mk0 (ε f) hεf_ne) a
  let _ : Algebra B k := εB.toRingHom.toAlgebra
  have _ : IsScalarTower k B k :=
    IsScalarTower.of_algebraMap_eq (fun r => (εB.commutes r).symm)
  have _ : IsScalarTower A B k :=
    IsScalarTower.of_algebraMap_eq (fun a => (hεB_alg a).symm)
  -- Build a `k`-linear equivalence `Derivation k A k ≃ₗ[k] Derivation k B k` via `DualNumbers k`!
  let toDualA : Derivation k A k → (A →ₐ[k] DualNumbers k) := fun D =>
    { toFun := fun a => TrivSqZeroExt.inl (ε a) + TrivSqZeroExt.inr (D a)
      map_one' := by simp [map_one]
      map_mul' := fun a b => by
        ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, D.leibniz]
          change ε a * D b + ε b * D a = ε a * D b + D a * ε b
          ring
      map_zero' := by simp
      map_add' := fun a b => by
        ext <;> simp [map_add]
      commutes' := fun r => by
        ext <;> simp [ε.commutes, TrivSqZeroExt.algebraMap_eq_inl] }
  have hunit_dual : ∀ D : Derivation k A k, IsUnit (toDualA D f) := fun D => by
    have hfst : TrivSqZeroExt.fst (toDualA D f) = ε f := by simp [toDualA]
    have hsnd : TrivSqZeroExt.snd (toDualA D f) = D f := by simp [toDualA]
    refine ⟨⟨toDualA D f,
      TrivSqZeroExt.inl (ε f)⁻¹ + TrivSqZeroExt.inr (-((ε f)⁻¹ * (ε f)⁻¹ * D f)), ?_, ?_⟩, rfl⟩
    · ext
      · simp [hfst, mul_inv_cancel₀ hεf_ne]
      · simp only [TrivSqZeroExt.snd_mul, hfst, hsnd, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, smul_eq_mul, op_smul_eq_mul]
        field_simp [hεf_ne]
        ring
    · ext
      · simp [hfst, inv_mul_cancel₀ hεf_ne]
      · simp only [TrivSqZeroExt.snd_mul, hfst, hsnd, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, smul_eq_mul, op_smul_eq_mul]
        field_simp [hεf_ne]
        ring
  let liftDual : Derivation k A k → (B →ₐ[k] DualNumbers k) := fun D =>
    { toRingHom := IsLocalization.Away.lift f (hunit_dual D)
      commutes' := fun r => by
        change IsLocalization.Away.lift f (hunit_dual D) (algebraMap A B (algebraMap k A r)) =
          algebraMap k (DualNumbers k) r
        rw [IsLocalization.Away.lift_eq]
        exact (toDualA D).commutes r }
  have hliftDual_fst : ∀ (D : Derivation k A k) (b : B),
      TrivSqZeroExt.fst (liftDual D b) = εB b := fun D => by
    have h : (TrivSqZeroExt.fstHom k k k).toRingHom.comp (liftDual D).toRingHom = εB.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        liftDual, IsLocalization.Away.lift_eq, hεB_alg]
      simp [toDualA]
    intro b; exact RingHom.congr_fun h b
  let liftDer : Derivation k A k → Derivation k B k := fun D =>
    { toFun := fun b => TrivSqZeroExt.snd (liftDual D b)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul, AlgHom.commutes,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, smul_zero, add_zero]
      map_one_eq_zero' := by simp [map_one]
      leibniz' := fun x y => by
        change TrivSqZeroExt.snd (liftDual D (x * y)) = _
        rw [map_mul, TrivSqZeroExt.snd_mul, hliftDual_fst, hliftDual_fst]
        simp only [smul_eq_mul, op_smul_eq_mul]
        change εB x * TrivSqZeroExt.snd (liftDual D y) + TrivSqZeroExt.snd (liftDual D x) * εB y =
          εB x * TrivSqZeroExt.snd (liftDual D y) + εB y * TrivSqZeroExt.snd (liftDual D x)
        ring }
  let resDer : Derivation k B k →ₗ[k] Derivation k A k :=
    { toFun := fun D' =>
        { toFun := fun a => D' (algebraMap A B a)
          map_add' := fun a b => by simp [map_add]
          map_smul' := fun r a => by
            change D' (algebraMap A B (r • a)) = r • D' (algebraMap A B a)
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k A B, ← Algebra.smul_def]
            exact D'.map_smul r (algebraMap A B a)
          map_one_eq_zero' := by simp [map_one]
          leibniz' := fun a b => by
            change D' (algebraMap A B (a * b)) = _
            rw [map_mul, D'.leibniz]
            change εB (algebraMap A B a) * D' (algebraMap A B b) +
                εB (algebraMap A B b) * D' (algebraMap A B a) =
              ε a * D' (algebraMap A B b) + ε b * D' (algebraMap A B a)
            rw [hεB_alg, hεB_alg] }
      map_add' := fun _ _ => by ext a; rfl
      map_smul' := fun _ _ => by ext a; rfl }
  have hres_lift : ∀ D : Derivation k A k, resDer (liftDer D) = D := fun D => by
    ext a
    change TrivSqZeroExt.snd (IsLocalization.Away.lift f (hunit_dual D) (algebraMap A B a)) = D a
    rw [IsLocalization.Away.lift_eq]
    simp [toDualA]
  have hlift_res : ∀ D' : Derivation k B k, liftDer (resDer D') = D' := fun D' => by
    -- Show `liftDual (resDer D')` equals the dual-number hom of `D'` by `IsLocalization.ringHom_ext`!
    let toDualB : B →ₐ[k] DualNumbers k :=
      { toFun := fun b => TrivSqZeroExt.inl (εB b) + TrivSqZeroExt.inr (D' b)
        map_one' := by simp [map_one]
        map_mul' := fun x y => by
          ext
          · simp [map_mul]
          · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, D'.leibniz]
            change εB x * D' y + εB y * D' x = εB x * D' y + D' x * εB y
            ring
        map_zero' := by simp
        map_add' := fun x y => by ext <;> simp [map_add]
        commutes' := fun r => by ext <;> simp [εB.commutes, TrivSqZeroExt.algebraMap_eq_inl] }
    have heq_ring : (liftDual (resDer D')).toRingHom = toDualB.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext a
      · simp [liftDual, toDualA, toDualB, hεB_alg]
      · simp [liftDual, toDualA, toDualB, resDer]
    ext b
    change TrivSqZeroExt.snd ((liftDual (resDer D')).toRingHom b) = D' b
    rw [heq_ring]
    simp [toDualB]
  let eDer : Derivation k B k ≃ₗ[k] Derivation k A k :=
    LinearEquiv.ofBijective resDer
      ⟨Function.LeftInverse.injective hlift_res, Function.RightInverse.surjective hres_lift⟩
  -- Now `Derivation k B k ≃ₗ[k] (Ω[B⁄k] →ₗ[B] k) ≃ₗ[k] (Fin n → k)`!
  let eK : (Ω[B⁄k] →ₗ[B] k) ≃ₗ[k] Derivation k B k :=
    (KaehlerDifferential.linearMapEquivDerivation k B).restrictScalars k
  have _ : Module.Free B Ω[B⁄k] := inferInstance
  have hrank : Module.rank B Ω[B⁄k] = n :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := B) n
  have hfinΩ : Module.Finite B Ω[B⁄k] := by
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd.out
    exact Module.Finite.of_basis P.basisKaehler
  let bΩ : Module.Basis (Fin n) B Ω[B⁄k] := by
    have hcard : Module.finrank B Ω[B⁄k] = n := by
      rw [Module.finrank, hrank]; simp
    exact (Module.Free.chooseBasis B Ω[B⁄k]).reindex
      ((Fintype.equivFin _).trans (finCongr (by rw [← Module.finrank_eq_card_chooseBasisIndex, hcard])))
  let eFin : (Ω[B⁄k] →ₗ[B] k) ≃ₗ[k] (Fin n → k) :=
    { toFun := fun φ i => φ (bΩ i)
      invFun := fun v => bΩ.constr k v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun φ => bΩ.ext fun i => by simp
      right_inv := fun v => by ext i; simp }
  let eTotal : Derivation k A k ≃ₗ[k] (Fin n → k) := eDer.symm.trans (eK.symm.trans eFin)
  refine ⟨Module.Finite.equiv eTotal.symm, ?_⟩
  rw [eTotal.finrank_eq, Module.finrank_fin_fun,
    ← algDim_eq_of_isStandardSmoothOfRelativeDimension (k := k) (B := B) n,
    algDim_localization_away (k := k) hf_ne]

private theorem algDim_eq_finrank_pointDerivation_aux
    {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A] :
    Module.Finite k (PointDerivation k A) ∧
      Module.finrank k (PointDerivation k A) = algDim A := by
  let ε := Bialgebra.counitAlgHom k A
  let p₀ := identityComponentIdeal k A
  let A₀ := A ⧸ p₀
  have _ : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
  have _ : Algebra.FormallySmooth k A := inferInstance
  have _ : IsDomain A₀ := isDomain_quotient_identityComponentIdeal k A
  have _ : Algebra.FiniteType k A₀ := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p₀)
    Ideal.Quotient.mk_surjective
  have _ : Algebra.Smooth k A₀ := smooth_of_reduced_hopfAlgebra
  -- Step 1: Identify `PointDerivation k A ≃ₗ[k] PointDerivation k A₀`!
  -- Because `Localization.AtPrime (ker ε)` is a domain, `p₀` maps to `0` there; since `A` is
  -- Noetherian, a single `f ∉ ker ε` annihilates `p₀`, so every `D : PointDerivation k A` kills `p₀`!
  let m : Ideal A := RingHom.ker ε.toRingHom
  have hm_max : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ε.toRingHom (fun c => ⟨algebraMap k A c, ε.commutes c⟩)
  have _ : m.IsMaximal := hm_max
  have _ : m.IsPrime := hm_max.isPrime
  have hp₀_le_m : p₀ ≤ m := identityComponentIdeal_le_ker_counit k A
  have _ : IsDomain (Localization.AtPrime m) :=
    isDomain_localization_atPrime_of_formallySmooth (k := k) m
  have hp₀_zero_loc : ∀ x ∈ p₀, algebraMap A (Localization.AtPrime m) x = 0 := by
    -- In the domain `Localization.AtPrime m`, the minimal prime `p₀.map algebraMap` is `⊥`!
    have hdisj : Disjoint (m.primeCompl : Set A) (p₀ : Set A) :=
      Set.disjoint_left.mpr fun s hs hsp => hs (hp₀_le_m hsp)
    have hmin_loc : Ideal.map (algebraMap A (Localization.AtPrime m)) p₀ ∈
        minimalPrimes (Localization.AtPrime m) := by
      have hp₀_min := identityComponentIdeal_mem_minimalPrimes k A
      refine ⟨⟨IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ p₀ hp₀_min.1.1 hdisj, bot_le⟩, ?_⟩
      intro Q hQ hQle
      have hQprime : Q.IsPrime := hQ.1
      have hcomap_prime : (Ideal.comap (algebraMap A (Localization.AtPrime m)) Q).IsPrime :=
        hQprime.comap _
      have hcomap_le : Ideal.comap (algebraMap A (Localization.AtPrime m)) Q ≤ p₀ := by
        intro x hx
        have hxm : algebraMap A (Localization.AtPrime m) x ∈ Ideal.map (algebraMap A (Localization.AtPrime m)) p₀ :=
          hQle hx
        rw [IsLocalization.mem_map_algebraMap_iff m.primeCompl (Localization.AtPrime m)] at hxm
        obtain ⟨⟨y, ⟨s, hs⟩⟩, hsy⟩ := hxm
        rw [← map_mul] at hsy
        obtain ⟨⟨t, ht⟩, htsy⟩ := (IsLocalization.eq_iff_exists m.primeCompl (Localization.AtPrime m)).mp hsy
        have hmem : t * s * x ∈ p₀ := by
          have : t * (s * x) = t * y.1 := by simpa [mul_assoc, mul_comm] using htsy
          rw [mul_assoc, this]
          exact p₀.mul_mem_left t y.2
        have hts_not : t * s ∉ p₀ := fun h => (m.primeCompl.mul_mem ht hs) (hp₀_le_m h)
        exact (hp₀_min.1.1.mem_or_mem hmem).resolve_left hts_not
      have heq_comap : p₀ ≤ Ideal.comap (algebraMap A (Localization.AtPrime m)) Q :=
        hp₀_min.2 ⟨hcomap_prime, bot_le⟩ hcomap_le
      rw [Ideal.map_le_iff_le_comap]
      exact heq_comap
    have hbot : Ideal.map (algebraMap A (Localization.AtPrime m)) p₀ = ⊥ := by
      have h0 : (⊥ : Ideal (Localization.AtPrime m)).IsPrime :=
        ⟨by simp, fun {a b} hab => by
          simpa [Ideal.mem_bot] using mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩
      exact le_antisymm (hmin_loc.2 ⟨h0, bot_le⟩ bot_le) bot_le
    intro x hx
    have : algebraMap A (Localization.AtPrime m) x ∈ (⊥ : Ideal (Localization.AtPrime m)) :=
      hbot ▸ Ideal.mem_map_of_mem _ hx
    exact Ideal.mem_bot.mp this
  have hD_kills_p₀ : ∀ (D : PointDerivation k A) (x : A), x ∈ p₀ → D x = 0 := by
    intro D x hx
    have h0 : algebraMap A (Localization.AtPrime m) x = 0 := hp₀_zero_loc x hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) x).mp h0
    have hDx := congrArg D hsx
    rw [D.apply_mul, map_zero] at hDx
    have hεx : Coalgebra.counit (R := k) x = 0 := hp₀_le_m hx
    rw [hεx, mul_zero, add_zero] at hDx
    have hεs : Coalgebra.counit (R := k) s ≠ 0 := hs
    exact (mul_eq_zero.mp hDx).resolve_left hεs
  -- `PointDerivation k A ≃ₗ[k] PointDerivation k A₀`:
  let π₀ : A →ₐc[k] A₀ := Bialgebra.Quotient.mkBialgHom p₀
  let eQuot : PointDerivation k A₀ ≃ₗ[k] PointDerivation k A :=
    { toFun := fun D₀ =>
        { toLinearMap := D₀.toLinearMap.comp π₀.toLinearMap
          leibniz := fun a b => by
            change D₀ (π₀ (a * b)) = _
            rw [map_mul, D₀.apply_mul]
            have hc : ∀ x : A, Coalgebra.counit (R := k) (π₀ x) = Coalgebra.counit (R := k) x := fun x =>
              LinearMap.congr_fun π₀.counit_comp x
            rw [hc a, hc b]
            rfl }
      invFun := fun D =>
        { toLinearMap := Submodule.liftQ (p₀.restrictScalars k) D.toLinearMap (fun x hx => hD_kills_p₀ D x hx)
          leibniz := fun a b => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
            change D (a * b) = _
            rw [D.apply_mul]
            rfl }
      map_add' := fun _ _ => by ext a; rfl
      map_smul' := fun _ _ => by ext a; rfl
      left_inv := fun D₀ => by
        ext a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rfl
      right_inv := fun D => by ext a; rfl }
  -- Step 2: Identify `PointDerivation k A₀ ≃ₗ[k] Derivation k A₀ k`!
  let ε₀ := Bialgebra.counitAlgHom k A₀
  let _ : Algebra A₀ k := ε₀.toRingHom.toAlgebra
  have _ : IsScalarTower k A₀ k :=
    IsScalarTower.of_algebraMap_eq (fun r => (ε₀.commutes r).symm)
  let eDer₀ : PointDerivation k A₀ ≃ₗ[k] Derivation k A₀ k :=
    { toFun := fun D =>
        { toFun := fun a => D a
          map_add' := fun a b => map_add D a b
          map_smul' := fun r a => map_smul D r a
          map_one_eq_zero' := D.apply_one
          leibniz' := fun a b => by
            change D (a * b) = _
            rw [D.apply_mul]
            change Coalgebra.counit (R := k) a * D b + D a * Coalgebra.counit (R := k) b =
              Coalgebra.counit (R := k) a * D b + Coalgebra.counit (R := k) b * D a
            ring }
      invFun := fun D =>
        { toLinearMap := D.toLinearMap
          leibniz := fun a b => by
            change D (a * b) = _
            rw [D.leibniz]
            change Coalgebra.counit (R := k) a * D b + Coalgebra.counit (R := k) b * D a =
              Coalgebra.counit (R := k) a * D b + D a * Coalgebra.counit (R := k) b
            ring }
      map_add' := fun _ _ => by ext a; rfl
      map_smul' := fun _ _ => by ext a; rfl
      left_inv := fun _ => by ext a; rfl
      right_inv := fun _ => by ext a; rfl }
  obtain ⟨hfin₀, hdim₀⟩ := finrank_derivation_eq_algDim_of_isDomain (k := k) (A := A₀) ε₀
  let eAll : PointDerivation k A ≃ₗ[k] Derivation k A₀ k := eQuot.symm.trans eDer₀
  refine ⟨Module.Finite.equiv eAll.symm, ?_⟩
  rw [eAll.finrank_eq, hdim₀, algDim_quotient_identityComponentIdeal]

/-- For a reduced finite-type commutative Hopf algebra `A` over `k = k̄`, the dimension of the
Lie algebra `PointDerivation k A` equals `algDim A`. (Finite-dimensionality holds for every
finite-type `A`: see the instance in `AlgGroups.Foundations.Lie.Finite`.) -/
theorem algDim_eq_finrank_pointDerivation
    {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A] :
    Module.finrank k (PointDerivation k A) = algDim A :=
  algDim_eq_finrank_pointDerivation_aux.2

/-- The `k`-subspace of `PointDerivation k A` consisting of point derivations vanishing on an ideal `I`. -/
def pointDerivationKill {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) : Submodule k (PointDerivation k A) where
  carrier := { D | ∀ x ∈ I, D x = 0 }
  add_mem' {D₁ D₂} h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  zero_mem' _ _ := rfl
  smul_mem' c {D} hD x hx := by simp [hD x hx]

/-- For a Hopf ideal `I` of `A`, `PointDerivation k (A ⧸ I)` is linearly equivalent to the
subspace `pointDerivationKill I` of `PointDerivation k A` vanishing on `I`. -/
noncomputable def pointDerivationQuotEquiv {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) [I.IsHopfIdeal k] :
    PointDerivation k (A ⧸ I) ≃ₗ[k] pointDerivationKill (k := k) I where
  toFun D₀ :=
    ⟨{ toLinearMap := D₀.toLinearMap.comp (Bialgebra.Quotient.mkBialgHom (R := k) I).toLinearMap
       leibniz := fun a b => by
         let π := Bialgebra.Quotient.mkBialgHom (R := k) I
         change D₀ (π (a * b)) = _
         rw [map_mul, D₀.apply_mul]
         have hc : ∀ x : A, Coalgebra.counit (R := k) (π x) = Coalgebra.counit (R := k) x := fun x =>
           LinearMap.congr_fun π.counit_comp x
         rw [hc a, hc b]
         rfl },
     fun x hx => by
       change D₀ (Ideal.Quotient.mk I x) = 0
       rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]⟩
  invFun D :=
    { toLinearMap := Submodule.liftQ (I.restrictScalars k) D.1.toLinearMap D.2
      leibniz := fun a b => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        change D.1 (a * b) = _
        rw [D.1.apply_mul]
        rfl }
  map_add' _ _ := Subtype.ext (by ext a; rfl)
  map_smul' _ _ := Subtype.ext (by ext a; rfl)
  left_inv D₀ := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  right_inv D := Subtype.ext (by ext a; rfl)

end SmoothDimension

/-! ### Section 2: Diagonalizable Centralizers (`centralizerIdeal = diagCentralizerIdeal`) -/

section DiagCentralizerBridge

variable {k A M : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [AddCommGroup M]

/-- If `J : Ideal A` is a Hopf ideal with `e : (A ⧸ J) ≃ₐc[k] DiagHopf k M`, then the
scheme-theoretic centralizer Hopf ideal `centralizerIdeal k A J` equals `diagCentralizerIdeal k A φ`
for `φ := e.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom J)`! -/
theorem centralizerIdeal_eq_diagCentralizerIdeal (J : Ideal A) [J.IsHopfIdeal k]
    (e : (A ⧸ J) ≃ₐc[k] DiagHopf k M) :
    centralizerIdeal k A J =
      diagCentralizerIdeal k A (e.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom (R := k) J)) := by
  let φ : A →ₐc[k] DiagHopf k M := e.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom (R := k) J)
  have hkills_iff : ∀ (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)),
      KillsIdeal k A (centralizerIdeal k A J) g ↔ KillsIdeal k A (diagCentralizerIdeal k A φ) g := by
    intro T _ _ g
    rw [killsIdeal_centralizerIdeal_iff k A J g, killsIdeal_diagCentralizerIdeal_iff T φ g]
    constructor
    · intro hcent
      have hdiag_kills : KillsIdeal k A J (diagCharT T φ) := fun x hx => by
        change AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (φ x) = 0
        have hφx : φ x = 0 := by
          change e (Ideal.Quotient.mk J x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        rw [hφx, map_zero]
      let ι₀ : T →ₐ[k] AddMonoidAlgebra T M := AddMonoidAlgebra.singleZeroAlgHom
      have hcomm := hcent (AddMonoidAlgebra T M) ι₀ (diagCharT T φ) hdiag_kills
      have hconv_eq : WithConv.toConv (ι₀.comp g.ofConv) = convPost k A ι₀ g := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        exact (convPost_ofConv_apply k ι₀ g a).symm
      rw [hconv_eq] at hcomm
      have hcomm' : diagCharT T φ * convPost k A ι₀ g *
          (diagCharT T φ)⁻¹ = convPost k A ι₀ g := by
        have h1 : convPost k A ι₀ g * diagCharT T φ =
            diagCharT T φ * convPost k A ι₀ g := by
          have := congrArg (· * convPost k A ι₀ g) hcomm
          simpa [mul_assoc] using this
        rw [← h1, mul_inv_cancel_right]
      exact hcomm'
    · intro horb T' _ _ ψ h hh
      let hQ : (A ⧸ J) →ₐ[k] T' := Ideal.Quotient.liftₐ J h.ofConv hh
      let hD : DiagHopf k M →ₐ[k] T' := hQ.comp e.symm.toBialgHom.toAlgHom
      have hhD_comp : hD.comp φ.toAlgHom = h.ofConv := by
        apply AlgHom.ext; intro a
        change hQ (e.symm (e (Ideal.Quotient.mk J a))) = h.ofConv a
        rw [e.symm_apply_apply]
        rfl
      -- Build `θ : AddMonoidAlgebra T M →ₐ[k] T'` sending `single m t ↦ ψ t * hD (single m 1)`.
      let fM : Multiplicative M →* T' :=
        { toFun := fun m => hD (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1)
          map_one' := by
            change hD (AddMonoidAlgebra.single (0 : M) 1) = 1
            rw [← AddMonoidAlgebra.one_def, map_one]
          map_mul' := fun m₁ m₂ => by
            change hD (AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) 1) =
              hD (AddMonoidAlgebra.single (Multiplicative.toAdd m₁) 1) *
              hD (AddMonoidAlgebra.single (Multiplicative.toAdd m₂) 1)
            rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul] }
      let θ : AddMonoidAlgebra T M →ₐ[k] T' :=
        AddMonoidAlgebra.liftNCAlgHom ψ fM (fun _ _ => Commute.all _ _)
      have hθ_single : ∀ (m : M) (t : T), θ (AddMonoidAlgebra.single m t) =
          ψ t * hD (AddMonoidAlgebra.single m 1) := fun m t => by
        change AddMonoidAlgebra.liftNC (ψ : T →+* T') fM (AddMonoidAlgebra.single m t) = _
        rw [AddMonoidAlgebra.liftNC_single]
        rfl
      have hθ_diag : convPost k A θ (diagCharT T φ) = h := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply]
        change θ (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (φ a)) = h.ofConv a
        have hcomp_θ : θ.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T)) = hD := by
          apply AddMonoidAlgebra.algHom_ext'
          · apply MonoidHom.ext; intro m
            change θ (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T)
              (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1)) =
              hD (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1)
            rw [AddMonoidAlgebra.mapAlgHom_single, map_one, hθ_single, map_one, one_mul]
          · apply AlgHom.ext; intro c
            change θ (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (AddMonoidAlgebra.single (0 : M) c)) =
              hD (AddMonoidAlgebra.single (0 : M) c)
            rw [AddMonoidAlgebra.mapAlgHom_single, hθ_single, ← AddMonoidAlgebra.one_def, map_one, mul_one]
            change ψ (algebraMap k T c) = hD (algebraMap k (DiagHopf k M) c)
            rw [AlgHom.commutes, AlgHom.commutes]
        exact (AlgHom.congr_fun hcomp_θ (φ a)).trans (AlgHom.congr_fun hhD_comp a)
      have hθ_const : convPost k A θ (convPost k A AddMonoidAlgebra.singleZeroAlgHom g) =
          WithConv.toConv (ψ.comp g.ofConv) := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply, convPost_ofConv_apply]
        change θ (AddMonoidAlgebra.single 0 (g.ofConv a)) = ψ (g.ofConv a)
        rw [hθ_single, ← AddMonoidAlgebra.one_def, map_one, mul_one]
      dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk] at horb
      have hpush := congrArg (convPost k A θ) horb
      rw [map_mul, map_mul, map_inv, hθ_diag, hθ_const] at hpush
      have hcomm1 : h * WithConv.toConv (ψ.comp g.ofConv) =
          WithConv.toConv (ψ.comp g.ofConv) * h := by
        have := congrArg (· * h) hpush
        simpa [mul_assoc] using this
      rw [← hcomm1, mul_inv_cancel_right]
  apply le_antisymm
  · intro x hx
    let B := A ⧸ diagCentralizerIdeal k A φ
    let π : WithConv (A →ₐ[k] B) := WithConv.toConv (Ideal.Quotient.mkₐ k (diagCentralizerIdeal k A φ))
    have hkill_diag : KillsIdeal k A (diagCentralizerIdeal k A φ) π := fun y hy => by
      change Ideal.Quotient.mk (diagCentralizerIdeal k A φ) y = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have hkill_cent := (hkills_iff B π).mpr hkill_diag
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hkill_cent x hx)
  · intro x hx
    let B := A ⧸ centralizerIdeal k A J
    let π : WithConv (A →ₐ[k] B) := WithConv.toConv (Ideal.Quotient.mkₐ k (centralizerIdeal k A J))
    have hkill_cent : KillsIdeal k A (centralizerIdeal k A J) π := fun y hy => by
      change Ideal.Quotient.mk (centralizerIdeal k A J) y = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have hkill_diag := (hkills_iff B π).mp hkill_cent
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hkill_diag x hx)

/-- **Smoothness of `C_G(D)`** for any diagonalizable closed subgroup scheme `D = Spec (A ⧸ J)`
inside a smooth affine group scheme `G = Spec A`! -/
theorem formallySmooth_centralizer_of_diagEquiv [Algebra.FormallySmooth k A]
    (J : Ideal A) [J.IsHopfIdeal k] (e : (A ⧸ J) ≃ₐc[k] DiagHopf k M) :
    Algebra.FormallySmooth k (A ⧸ centralizerIdeal k A J) := by
  rw [centralizerIdeal_eq_diagCentralizerIdeal J e]
  exact formallySmooth_diagCentralizer _

/-- **Reducedness of `C_G(D)`** for any diagonalizable closed subgroup scheme `D = Spec (A ⧸ J)`
inside a smooth/reduced finite-type affine group scheme `G = Spec A` over `k = k̄`! -/
theorem isReduced_centralizer_of_diagEquiv [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (J : Ideal A) [J.IsHopfIdeal k] (e : (A ⧸ J) ≃ₐc[k] DiagHopf k M) :
    _root_.IsReduced (A ⧸ centralizerIdeal k A J) := by
  have : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
  have : Algebra.FormallySmooth k (A ⧸ centralizerIdeal k A J) :=
    formallySmooth_centralizer_of_diagEquiv J e
  exact isReduced_of_formallySmooth (k := k)

end DiagCentralizerBridge

/-! ### Section 3: Connectedness and Unipotence of `U_G(c)` -/

section DynamicUnipotentConnected

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

private lemma group_conj_comm {G : Type*} [Group G] (c₁ c₂ u : G) (hc : c₁ * c₂ = c₂ * c₁) :
    c₂ * (c₁ * u * c₁⁻¹) * c₂⁻¹ = (c₁ * c₂) * u * (c₁ * c₂)⁻¹ := by
  rw [hc, mul_inv_rev]; group

lemma cocharT_ofConv_eq (T : Type u) [CommRing T] [Algebra k T]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (a : A) :
    (cocharT k T c).ofConv a = AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (cocharBialgHom c a) := by
  change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (cocharAlg k c a) = _
  rw [← cocharBialgHom_toAlgHom]; rfl

lemma cocharT_k_ofConv (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (a : A) :
    (cocharT k k c).ofConv a = cocharBialgHom c a := by
  rw [cocharT_ofConv_eq, show Algebra.ofId k k = AlgHom.id k k from Subsingleton.elim _ _,
    AddMonoidAlgebra.mapAlgHom_id, AlgHom.id_apply]

lemma gmEvalUnit_single (t : kˣ) (n : ℤ) (r : k) :
    GmHopf.evalUnit k t (AddMonoidAlgebra.single n r) = r * (t : k) ^ n := by
  have h : AddMonoidAlgebra.single n r = algebraMap k (GmHopf k) r * LaurentPolynomial.T n := by
    change AddMonoidAlgebra.single n r =
      AddMonoidAlgebra.single (0 : ℤ) r * AddMonoidAlgebra.single n (1 : k)
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [h, map_mul, AlgHom.commutes, GmHopf.evalUnit_T]
  simp
  
lemma gmEvalUnit_polyToLaurent (t : kˣ) (p : Polynomial k) :
    GmHopf.evalUnit k t (polyToLaurent k p) = Polynomial.aeval (t : k) p := by
  have h : (GmHopf.evalUnit k t).comp (polyToLaurent k) = Polynomial.aeval (t : k) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Polynomial.aeval_X, polyToLaurent, GmHopf.evalUnit_T, zpow_one]
  exact AlgHom.congr_fun h p

private lemma gmHopf_as_sum (f : GmHopf k) :
    f = ∑ n ∈ f.coeff.support, AddMonoidAlgebra.single n (f.coeff n) := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
  change f.coeff q = (∑ n ∈ f.coeff.support, AddMonoidAlgebra.single n (f.coeff n)).coeff q
  have hsum : ∀ (s : Finset ℤ) (g : ℤ → GmHopf k),
      (∑ n ∈ s, g n).coeff q = ∑ n ∈ s, (g n).coeff q := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, add_apply, ih]
  rw [hsum]
  simp_rw [AddMonoidAlgebra.coeff_single]
  by_cases hq : q ∈ f.coeff.support
  · rw [Finset.sum_eq_single q (fun n _ hnq => Finsupp.single_eq_of_ne (Ne.symm hnq)) (fun h => absurd hq h),
      Finsupp.single_eq_same]
  · rw [Finsupp.notMem_support_iff.mp hq]
    exact (Finset.sum_eq_zero fun n hn =>
      Finsupp.single_eq_of_ne (fun h : q = n => hq (h ▸ hn))).symm

private lemma poly_finset_sum_coeff_k {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

/-- Helper: if a reduced finite-type Hopf algebra `B` over `k = k̄` has every `k`-point killing
`identityComponentIdeal k B`, then `B` is an integral domain (`Spec B` is connected)! -/
theorem isDomain_of_forall_kPoint_kills_identityComponent [IsAlgClosed k]
    [Algebra.FiniteType k A] [_root_.IsReduced A]
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (identityComponentIdeal k A) g) :
    IsDomain A := by
  have hbot : identityComponentIdeal k A = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨g, hg⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hx0
    exact hg (h (WithConv.toConv g) x hx)
  have _ : (⊥ : Ideal A).IsPrime := hbot ▸ identityComponentIdeal_isPrime k A
  have _ : IsDomain (A ⧸ (⊥ : Ideal A)) := Ideal.Quotient.isDomain ⊥
  exact (RingEquiv.quotientBot A).symm.isDomain

/-- **Connectedness of `U_G(c)`**: for any reduced finite-type Hopf algebra `A` over `k = k̄` and
any cocharacter `c : 𝔾_m → G`, the coordinate ring `A ⧸ dynamicUnipotentIdeal k A c` is an
integral domain (`U_G(c)` is connected)! -/
theorem isDomain_dynamicUnipotent [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := by
  let IU := dynamicUnipotentIdeal k A c
  let B := A ⧸ IU
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IU) Ideal.Quotient.mk_surjective
  have _ : _root_.IsReduced B := isReduced_dynamicUnipotent c
  apply isDomain_of_forall_kPoint_kills_identityComponent (k := k)
  intro uB
  -- Lift `uB` to `u ∈ U_G(c)(k)` and take its `𝔸¹`-orbit `ψ : A →ₐ[k] Polynomial k`!
  let u : WithConv (A →ₐ[k] k) := WithConv.toConv (uB.ofConv.comp (Ideal.Quotient.mkₐ k IU))
  have hu_kills : KillsIdeal k A IU u := fun x hx => by
    change uB.ofConv (Ideal.Quotient.mk IU x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hu_uni : u ∈ uniSubgroup k k c := (killsIdeal_unipotent_iff k u).mp hu_kills
  obtain ⟨ψ, hψ_zero, hψ_poly⟩ := hu_uni
  -- Show `ψ` kills `IU`, i.e., `ψ ∈ uniSubgroup k (Polynomial k) c`? Even more directly:
  -- check `orbitHom (Polynomial k) c ψ = convPost scale ψ` by pushing into `GmHopf (GmHopf k)`!
  let Rts := GmHopf (Polynomial k)
  let scaleR : Polynomial k →ₐ[k] Rts := Polynomial.aeval (AddMonoidAlgebra.single (1 : ℤ) Polynomial.X)
  have hscale_coeff : ∀ (p : Polynomial k) (q : ℤ),
      (scaleR p).coeff q =
        match q with
        | Int.ofNat r => Polynomial.C (p.coeff r) * Polynomial.X ^ r
        | Int.negSucc _ => 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      intro q
      rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, h₁, h₂]
      cases q with
      | ofNat r => dsimp only; rw [Polynomial.coeff_add, map_add, add_mul]
      | negSucc _ => simp
    | monomial n a =>
      intro q
      rw [Polynomial.aeval_monomial, AddMonoidAlgebra.single_pow]
      change (AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C a) *
        AddMonoidAlgebra.single (n • (1 : ℤ)) (Polynomial.X ^ n)).coeff q = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, nsmul_eq_mul, mul_one,
        AddMonoidAlgebra.coeff_single]
      cases q with
      | ofNat r =>
        dsimp only
        by_cases hnr : (n : ℤ) = (r : ℤ)
        · have hnr' : n = r := Int.ofNat.inj hnr
          subst hnr'
          simp [Polynomial.coeff_monomial]
        · have hnr' : n ≠ r := fun h => hnr (congrArg Int.ofNat h)
          change (Finsupp.single (n : ℤ) (Polynomial.C a * Polynomial.X ^ n)) (r : ℤ) = _
          rw [Finsupp.single_eq_of_ne (Ne.symm hnr), Polynomial.coeff_monomial,
            Finsupp.single_eq_of_ne (Ne.symm hnr'), map_zero, zero_mul]
      | negSucc m =>
        dsimp only
        have hne : Int.negSucc m ≠ (n : ℤ) := by omega
        exact Finsupp.single_eq_of_ne hne
  -- Push `orbitHom (Polynomial k) c ψ` and `convPost scaleR ψ` into `GmHopf (GmHopf k)` via `mapAlgHom ℤ (polyT k k)`:
  let ιP : Rts →ₐ[k] GmHopf (GmHopf k) := AddMonoidAlgebra.mapAlgHom ℤ (polyT k k)
  have hιP_inj : Function.Injective ιP := by
    intro f₁ f₂ h
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
    apply polyT_injective k k
    have hq := congrArg (fun f : GmHopf (GmHopf k) => f.coeff q) h
    dsimp only [ιP] at hq
    rw [AddMonoidAlgebra.coeff_mapAlgHom, AddMonoidAlgebra.coeff_mapAlgHom] at hq
    exact hq
  -- Define `mulTT : GmHopf k →ₐ[k] GmHopf (GmHopf k)` sending `T^n ↦ s^n T^n`!
  let mulTTG : Multiplicative ℤ →* GmHopf (GmHopf k) :=
    { toFun := fun n => AddMonoidAlgebra.single (Multiplicative.toAdd n)
        (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : k))
      map_one' := by
        change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : k)) = 1
        rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
      map_mul' := fun m₁ m₂ => by
        change AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)
          (AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) (1 : k)) =
          AddMonoidAlgebra.single (Multiplicative.toAdd m₁)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₁) (1 : k)) *
          AddMonoidAlgebra.single (Multiplicative.toAdd m₂)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₂) (1 : k))
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul] }
  let mulTT : GmHopf k →ₐ[k] GmHopf (GmHopf k) :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId k (GmHopf (GmHopf k))) mulTTG
      (fun _ _ => Commute.all _ _)
  have hmulTT_single : ∀ (n : ℤ) (r : k),
      mulTT (AddMonoidAlgebra.single n r) = AddMonoidAlgebra.single n (AddMonoidAlgebra.single n r) := by
    intro n r
    have h1 := AddMonoidAlgebra.liftNC_single
      (f := (Algebra.ofId k (GmHopf (GmHopf k))).toRingHom) (g := mulTTG) n r
    change (AddMonoidAlgebra.liftNC (Algebra.ofId k (GmHopf (GmHopf k))).toRingHom mulTTG)
      (AddMonoidAlgebra.single n r) = _
    rw [h1]
    change algebraMap k (GmHopf (GmHopf k)) r * AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : k)) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hιP_scale : ιP.comp scaleR = mulTT.comp (polyT k k) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply]
    dsimp only [scaleR]
    rw [Polynomial.aeval_X]
    have hX : polyT k k Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (1 : k) := by
      have hm := polyToLaurent_monomial k 1 (1 : k)
      simpa [polyT, Polynomial.monomial_one_right_eq_X_pow] using hm
    rw [hX, hmulTT_single]
    dsimp only [ιP]
    rw [AddMonoidAlgebra.mapAlgHom_single, hX]
  -- Now verify `convPost ιP (orbitHom c ψ) = convPost mulTT (orbitHom c u)`!
  have hιP_orb : convPost k A ιP (orbitHom k (Polynomial k) c ψ) =
      convPost k A ιP (convPost k A scaleR ψ) := by
    have hRHS : convPost k A ιP (convPost k A scaleR ψ) =
        convPost k A mulTT (orbitHom k k c u) := by
      rw [← hψ_poly]
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      exact AlgHom.congr_fun hιP_scale (ψ.ofConv a)
    rw [hRHS]
    let τ₁ : GmHopf k →ₐ[k] GmHopf (GmHopf k) := AddMonoidAlgebra.singleZeroAlgHom
    let τ₂ : GmHopf k →ₐ[k] GmHopf (GmHopf k) := AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
    let φc := cocharBialgHom c
    have hc_id : (cocharT k k c).ofConv = φc.toAlgHom := by
      apply AlgHom.ext; intro a; exact cocharT_k_ofConv c a
    have h1 : (convPost k A τ₁ (cocharT k k c)).ofConv.toLinearMap =
        τ₁.toLinearMap ∘ₗ φc.toLinearMap := by
      apply LinearMap.ext; intro x
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, convPost_ofConv_apply, hc_id]
      rfl
    have h2 : (convPost k A τ₂ (cocharT k k c)).ofConv.toLinearMap =
        τ₂.toLinearMap ∘ₗ φc.toLinearMap := by
      apply LinearMap.ext; intro x
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, convPost_ofConv_apply, hc_id]
      rfl
    have hmul_c : convPost k A mulTT (cocharT k k c) =
        convPost k A τ₁ (cocharT k k c) * convPost k A τ₂ (cocharT k k c) := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, hc_id]
      change mulTT (φc a) =
        (Algebra.TensorProduct.lmul' k (S := GmHopf (GmHopf k))).toLinearMap
          (TensorProduct.map (convPost k A τ₁ (cocharT k k c)).ofConv.toLinearMap
            (convPost k A τ₂ (cocharT k k c)).ofConv.toLinearMap (Coalgebra.comul (R := k) a))
      rw [h1, h2, TensorProduct.map_comp, LinearMap.comp_apply]
      have hcom := LinearMap.congr_fun φc.map_comp_comul a
      simp only [LinearMap.comp_apply] at hcom
      rw [hcom]
      have hlin : mulTT.toLinearMap =
          (Algebra.TensorProduct.lmul' k (S := GmHopf (GmHopf k))).toLinearMap ∘ₗ
            TensorProduct.map τ₁.toLinearMap τ₂.toLinearMap ∘ₗ Coalgebra.comul (R := k) := by
        apply LinearMap.ext; intro z
        induction z using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        | single n r =>
          have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, map_smul]
          congr 1
          simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, hmulTT_single,
            AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, Algebra.TensorProduct.lmul'_apply_tmul]
          change AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : k)) =
            AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single n (1 : k)) *
              AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom (AddMonoidAlgebra.single n (1 : k))
          rw [AddMonoidAlgebra.mapAlgHom_single]
          change _ = AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single n (1 : k)) *
            AddMonoidAlgebra.single n (AddMonoidAlgebra.single (0 : ℤ) (1 : k))
          rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
            add_zero, mul_one]
      exact LinearMap.congr_fun hlin (φc a)
    have hcomm_c : convPost k A τ₁ (cocharT k k c) * convPost k A τ₂ (cocharT k k c) =
        convPost k A τ₂ (cocharT k k c) * convPost k A τ₁ (cocharT k k c) := by
      rw [← hmul_c]
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, hc_id]
      change mulTT (φc a) =
        (Algebra.TensorProduct.lmul' k (S := GmHopf (GmHopf k))).toLinearMap
          (TensorProduct.map (convPost k A τ₂ (cocharT k k c)).ofConv.toLinearMap
            (convPost k A τ₁ (cocharT k k c)).ofConv.toLinearMap (Coalgebra.comul (R := k) a))
      rw [h1, h2, TensorProduct.map_comp, LinearMap.comp_apply]
      have hcom := LinearMap.congr_fun φc.map_comp_comul a
      simp only [LinearMap.comp_apply] at hcom
      rw [hcom]
      have hlin : mulTT.toLinearMap =
          (Algebra.TensorProduct.lmul' k (S := GmHopf (GmHopf k))).toLinearMap ∘ₗ
            TensorProduct.map τ₂.toLinearMap τ₁.toLinearMap ∘ₗ Coalgebra.comul (R := k) := by
        apply LinearMap.ext; intro z
        induction z using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        | single n r =>
          have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, map_smul]
          congr 1
          simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, hmulTT_single,
            AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, Algebra.TensorProduct.lmul'_apply_tmul]
          change AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : k)) =
            AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom (AddMonoidAlgebra.single n (1 : k)) *
              AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single n (1 : k))
          rw [AddMonoidAlgebra.mapAlgHom_single]
          change _ = AddMonoidAlgebra.single n (AddMonoidAlgebra.single (0 : ℤ) (1 : k)) *
            AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single n (1 : k))
          rw [AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
            zero_add, mul_one]
      exact LinearMap.congr_fun hlin (φc a)
    have hιP_c : convPost k A ιP (cocharT k (Polynomial k) c) =
        convPost k A τ₂ (cocharT k k c) := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, cocharT_ofConv_eq, cocharT_ofConv_eq]
      have hcomp : ιP.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial k))) =
          τ₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k k)) := by
        apply AddMonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro n
          change AddMonoidAlgebra.mapAlgHom ℤ (polyT k k)
              (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial k))
                (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : k))) =
            AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
              (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k k)
                (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : k)))
          rw [AddMonoidAlgebra.mapAlgHom_single, map_one, AddMonoidAlgebra.mapAlgHom_single, map_one,
            AddMonoidAlgebra.mapAlgHom_single, map_one, AddMonoidAlgebra.mapAlgHom_single, map_one]
        · exact Subsingleton.elim _ _
      exact AlgHom.congr_fun hcomp (cocharBialgHom c a)
    have hιP_const : convPost k A ιP (convPost k A (laurentConst k (Polynomial k)) ψ) =
        convPost k A τ₁ (orbitHom k k c u) := by
      rw [← hψ_poly]
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      change ιP (AddMonoidAlgebra.single (0 : ℤ) (ψ.ofConv a)) =
        AddMonoidAlgebra.single (0 : ℤ) (polyT k k (ψ.ofConv a))
      exact AddMonoidAlgebra.mapAlgHom_single _ 0 _
    have hmul_const : convPost k A mulTT (convPost k A (laurentConst k k) u) =
        convPost k A τ₁ (convPost k A (laurentConst k k) u) := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      change mulTT (AddMonoidAlgebra.single (0 : ℤ) (u.ofConv a)) =
        AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (u.ofConv a))
      exact hmulTT_single 0 (u.ofConv a)
    dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv, hιP_c, hιP_const]
    dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hmul_c, hmul_const]
    exact group_conj_comm (G := WithConv (A →ₐ[k] GmHopf (GmHopf k)))
      (convPost k A τ₁ (cocharT k k c)) (convPost k A τ₂ (cocharT k k c))
      (convPost k A τ₁ (convPost k A (laurentConst k k) u)) hcomm_c
  have horb_ψ : orbitHom k (Polynomial k) c ψ = convPost k A scaleR ψ := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    apply hιP_inj
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv hιP_orb) a
    rw [convPost_ofConv_apply, convPost_ofConv_apply] at h
    exact h
  -- Deduce `KillsIdeal k A IU ψ`!
  have hψ_kills : KillsIdeal k A IU ψ := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩
      · have h1 := congrArg (fun f : WithConv (A →ₐ[k] Rts) => (f.ofConv a).coeff n) horb_ψ
        rw [orbitHom_coeff, convPost_ofConv_apply, hscale_coeff] at h1
        cases n with
        | ofNat m => exact absurd hn (not_lt.mpr (Int.natCast_nonneg m))
        | negSucc _ => exact h1
      · have h1 := congrArg (fun f : WithConv (A →ₐ[k] Rts) => (f.ofConv a).coeff 0) horb_ψ
        rw [orbitHom_coeff, convPost_ofConv_apply, hscale_coeff] at h1
        simp only [pow_zero, mul_one] at h1
        have h0 : (ψ.ofConv a).coeff 0 = Coalgebra.counit (R := k) a := by
          have := AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.mp hψ_zero)) a
          rw [convPost_ofConv_apply] at this
          simpa [evalZeroT, Polynomial.coeff_zero_eq_eval_zero] using this
        rw [map_sub, h1, h0, AlgHom.commutes]
        exact sub_self _
    · exact map_zero _
    · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro r _ _ hb; rw [smul_eq_mul, map_mul, hb, mul_zero]
  -- Factor `ψ` through `ψB : B →ₐ[k] Polynomial k`!
  let ψB : B →ₐ[k] Polynomial k := Ideal.Quotient.liftₐ IU ψ.ofConv hψ_kills
  -- `ker ψB` is a prime ideal of `B` contained in `ker εB`, so `identityComponentIdeal k B ≤ ker ψB`!
  have hker_prime : (RingHom.ker ψB.toRingHom).IsPrime := RingHom.ker_isPrime ψB.toRingHom
  have hker_le_counit : RingHom.ker ψB.toRingHom ≤ RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom := by
    intro b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [RingHom.mem_ker] at hb ⊢
    have hψa : ψ.ofConv a = 0 := hb
    have h0 := AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.mp hψ_zero)) a
    rw [convPost_ofConv_apply, hψa, map_zero] at h0
    exact h0.symm
  obtain ⟨q, hq_min, hq_le⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker ψB.toRingHom) bot_le
  have hq_eq : q = identityComponentIdeal k B :=
    eq_identityComponentIdeal_of_mem_minimalPrimes k B hq_min (le_trans hq_le hker_le_counit)
  have hp₀_le_ker : identityComponentIdeal k B ≤ RingHom.ker ψB.toRingHom := hq_eq ▸ hq_le
  -- Evaluate at `t = 1`: `aeval 1 ∘ ψB = uB`!
  have hev1 : (Polynomial.aeval (1 : k)).comp ψB = uB.ofConv := by
    apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
    change Polynomial.aeval (1 : k) (ψ.ofConv a) = u.ofConv a
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (congrArg (convPost k A (evalOneT k k)) hψ_poly)) a
    rw [convPost_ofConv_apply, convPost_ofConv_apply] at h1
    have hL : evalOneT k k (polyT k k (ψ.ofConv a)) = Polynomial.aeval (1 : k) (ψ.ofConv a) :=
      gmEvalUnit_polyToLaurent (1 : kˣ) (ψ.ofConv a)
    have hR : convPost k A (evalOneT k k) (orbitHom k k c u) = u := by
      dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_mul, map_mul, map_inv]
      have hc1 : convPost k A (evalOneT k k) (cocharT k k c) = 1 := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, cocharT_k_ofConv]
        have hev_counit : (GmHopf.evalUnit k (1 : kˣ)).toLinearMap = Coalgebra.counit (R := k) (A := GmHopf k) := by
          apply LinearMap.ext; intro z
          induction z using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | single n r =>
            change GmHopf.evalUnit k (1 : kˣ) (AddMonoidAlgebra.single n r) =
              Coalgebra.counit (R := k) (AddMonoidAlgebra.single n r)
            rw [gmEvalUnit_single, AddMonoidAlgebra.counit_single]
            simp
        exact (LinearMap.congr_fun hev_counit (cocharBialgHom c x)).trans
          (LinearMap.congr_fun (cocharBialgHom c).counit_comp x)
      have hu1 : convPost k A (evalOneT k k) (convPost k A (laurentConst k k) u) = u := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply]
        change (GmHopf.evalUnit k (1 : kˣ)) (algebraMap k (GmHopf k) (u.ofConv x)) = u.ofConv x
        exact AlgHom.commutes (GmHopf.evalUnit k (1 : kˣ)) (u.ofConv x)
      rw [hc1, hu1, one_mul, inv_one, mul_one]
    rw [← hL, h1]
    exact AlgHom.congr_fun (congrArg WithConv.ofConv hR) a
  -- Therefore `uB` kills `identityComponentIdeal k B`!
  intro b hb
  rw [← AlgHom.congr_fun hev1 b, AlgHom.comp_apply]
  have h0 : ψB b = 0 := hp₀_le_ker hb
  rw [h0, map_zero]

/-- Every `k`-point `u ∈ U_G(c)(k)` is a unipotent point (`IsUnipotentPoint u`)! -/
theorem isUnipotentPoint_of_mem_uniSubgroup [IsAlgClosed k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) :
    IsUnipotentPoint u := by
  classical
  rw [isUnipotentPoint_iff_forall_subcomodule]
  intro W₀ hWfin
  let W := W₀.toSubmodule
  -- Decompose `W` into `ℤ`-weight spaces for `c` using `cocharBialgHom c : A →ₐc[k] GmHopf k`!
  let φc := cocharBialgHom c
  -- Helper: any `f : A →ₗ[k] k` acts on `W` via `act f w = (id_W ⊗ f) (coact w)`!
  let act : (A →ₗ[k] k) → (W →ₗ[k] W) := fun f =>
    (TensorProduct.rid k W).toLinearMap ∘ₗ f.lTensor W ∘ₗ W₀.toComodule.coact
  have hact_mul : ∀ (f₁ f₂ : A →ₗ[k] k),
      act f₁ ∘ₗ act f₂ =
        act ((LinearMap.mul' k k) ∘ₗ TensorProduct.map f₁ f₂ ∘ₗ Coalgebra.comul (R := k)) := by
    intro f₁ f₂
    apply LinearMap.ext; intro w
    have hcoassoc := LinearMap.congr_fun W₀.toComodule.coassoc w
    -- Apply `ev : (W ⊗ A) ⊗ A → W` (`(w ⊗ a) ⊗ b ↦ (f₁ a * f₂ b) • w`) to `hcoassoc`!
    let evL : (W ⊗[k] A) ⊗[k] A →ₗ[k] W :=
      (TensorProduct.rid k W).toLinearMap ∘ₗ f₂.lTensor W ∘ₗ
        (((TensorProduct.rid k W).toLinearMap ∘ₗ f₁.lTensor W).rTensor A)
    let evR : W ⊗[k] (A ⊗[k] A) →ₗ[k] W :=
      (TensorProduct.rid k W).toLinearMap ∘ₗ
        ((LinearMap.mul' k k) ∘ₗ TensorProduct.map f₁ f₂).lTensor W
    have hev : evR ∘ₗ (TensorProduct.assoc k W A A).toLinearMap = evL := by
      apply TensorProduct.ext'; intro t b
      induction t using TensorProduct.inductionOn with
      | tmul x a =>
        simp only [evL, evR, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
          LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, TensorProduct.rid_tmul, smul_smul, mul_comm]
      | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    -- Wait: check order of `f₁` and `f₂` in `act f₁ ∘ act f₂`!
    -- `act f₁ (act f₂ w)` applies `f₂` FIRST (to the outer `A` factor) and `f₁` SECOND (to the inner `A` factor)!
    have hL : evL (W₀.toComodule.coact.rTensor A (W₀.toComodule.coact w)) = act f₁ (act f₂ w) := by
      have hcomm : evL ∘ₗ W₀.toComodule.coact.rTensor A =
          act f₁ ∘ₗ (TensorProduct.rid k W).toLinearMap ∘ₗ f₂.lTensor W := by
        apply TensorProduct.ext'; intro x b
        simp only [evL, act, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, map_smul]
      exact LinearMap.congr_fun hcomm (W₀.toComodule.coact w)
    have hR : evR ((Coalgebra.comul (R := k)).lTensor W (W₀.toComodule.coact w)) =
        act ((LinearMap.mul' k k) ∘ₗ TensorProduct.map f₁ f₂ ∘ₗ Coalgebra.comul (R := k)) w := by
      dsimp only [evR, act]
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        ← LinearMap.comp_apply (f := LinearMap.lTensor _ _), ← LinearMap.lTensor_comp]
      rfl
    change act f₁ (act f₂ w) = _
    rw [← hL, ← hR, ← hev, LinearMap.comp_apply]
    simp only [LinearMap.comp_apply] at hcoassoc
    exact congrArg evR hcoassoc
  have hact_counit : act (Coalgebra.counit (R := k)) = LinearMap.id := by
    apply LinearMap.ext; intro w
    exact LinearMap.congr_fun W₀.toComodule.counit w
  have hact_aut : ∀ g : WithConv (A →ₐ[k] k), act g.ofConv.toLinearMap = (W₀.toComodule.toAutHom g).toLinearMap :=
    fun _ => rfl
  -- Define weight functionals `f_n := coeff n ∘ φc : A →ₗ[k] k` and projections `P n := act (f_n)`!
  let coeffL : ℤ → (GmHopf k →ₗ[k] k) := fun n =>
    { toFun := fun f => f.coeff n
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => AddMonoidAlgebra.coeff_smul_apply r f n }
  let fn : ℤ → (A →ₗ[k] k) := fun n => coeffL n ∘ₗ φc.toLinearMap
  let P : ℤ → (W →ₗ[k] W) := fun n => act (fn n)
  have hP_eq : ∀ (n : ℤ) (w : W), P n w =
      (TensorProduct.rid k W).toLinearMap
        ((coeffL n).lTensor W (φc.toLinearMap.lTensor W (W₀.toComodule.coact w))) := fun n w => by
    dsimp only [P, act, fn]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply]
  -- Helper: convolution of `fn m` and `fn n`!
  have hfn_conv : ∀ m n : ℤ,
      (LinearMap.mul' k k) ∘ₗ TensorProduct.map (fn m) (fn n) ∘ₗ Coalgebra.comul (R := k) =
        if m = n then fn n else 0 := by
    intro m n
    apply LinearMap.ext; intro a
    have h1 : TensorProduct.map (fn m) (fn n) (Coalgebra.comul (R := k) a) =
        TensorProduct.map (coeffL m) (coeffL n) (Coalgebra.comul (R := k) (φc a)) := by
      have hcom := LinearMap.congr_fun φc.map_comp_comul a
      simp only [LinearMap.comp_apply] at hcom
      change _ = TensorProduct.map (coeffL m) (coeffL n) (Coalgebra.comul (R := k) (φc.toLinearMap a))
      rw [← hcom]
      change (TensorProduct.map (coeffL m ∘ₗ φc.toLinearMap) (coeffL n ∘ₗ φc.toLinearMap)) _ = _
      rw [TensorProduct.map_comp, LinearMap.comp_apply]
    simp only [LinearMap.comp_apply, h1]
    have hgm : ∀ z : GmHopf k,
        (LinearMap.mul' k k) (TensorProduct.map (coeffL m) (coeffL n) (Coalgebra.comul (R := k) z)) =
          if m = n then z.coeff n else 0 := fun z => by
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ =>
        simp only [map_add, h₁, h₂, AddMonoidAlgebra.coeff_add, add_apply]
        split_ifs <;> simp
      | single q r =>
        have hsr : AddMonoidAlgebra.single q r = r • AddMonoidAlgebra.single q (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsr, map_smul, map_smul, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply]
        simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        change r * ((AddMonoidAlgebra.single q (1 : k)).coeff m * (AddMonoidAlgebra.single q (1 : k)).coeff n) =
          if m = n then r * (AddMonoidAlgebra.single q (1 : k)).coeff n else 0
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hqm : m = q
        · subst hqm
          by_cases hmn : m = n
          · subst hmn; simp
          · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hmn), mul_zero, mul_zero,
              ite_eq_right (fun h => absurd h hmn)]
        · rw [Finsupp.single_eq_of_ne hqm, zero_mul, mul_zero]
          split_ifs with hmn
          · subst hmn; rw [Finsupp.single_eq_of_ne hqm, mul_zero]
          · rfl
    rw [hgm (φc a)]
    split_ifs <;> rfl
  have hP_proj : ∀ m n : ℤ, P m ∘ₗ P n = if m = n then P n else 0 := by
    intro m n
    dsimp only [P]
    rw [hact_mul, hfn_conv]
    split_ifs
    · rfl
    · apply LinearMap.ext; intro w; simp [act]
  -- Find a finite set `S : Finset ℤ` supporting all weights of `W` (`∑ n ∈ S, P n = id`)!
  let bW := Module.finBasis k W
  have hW_fin_supp : ∃ S : Finset ℤ, (∀ n ∉ S, P n = 0) ∧ ∑ n ∈ S, P n = LinearMap.id := by
    have hsupp_tensor : ∀ z : W ⊗[k] GmHopf k, ∃ T : Finset ℤ,
        (∀ n ∉ T, (TensorProduct.rid k W).toLinearMap ((coeffL n).lTensor W z) = 0) ∧
        ∑ n ∈ T, (TensorProduct.rid k W).toLinearMap ((coeffL n).lTensor W z) =
          (TensorProduct.rid k W).toLinearMap ((Coalgebra.counit (R := k) (A := GmHopf k)).lTensor W z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x f =>
        refine ⟨f.coeff.support, fun n hn => ?_, ?_⟩
        · simp only [LinearMap.lTensor_tmul]
          have h0 : f.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
          change f.coeff n • x = 0
          rw [h0, zero_smul]
        · simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
          change ∑ n ∈ f.coeff.support, f.coeff n • x = (Coalgebra.counit (R := k) f) • x
          rw [← Finset.sum_smul]
          congr 1
      | add z₁ z₂ h₁ h₂ =>
        obtain ⟨T₁, h1_out, h1_sum⟩ := h₁
        obtain ⟨T₂, h2_out, h2_sum⟩ := h₂
        refine ⟨T₁ ∪ T₂, fun n hn => ?_, ?_⟩
        · rw [Finset.mem_union, not_or] at hn
          rw [map_add, map_add, h1_out n hn.1, h2_out n hn.2, add_zero]
        · simp_rw [map_add]
          rw [Finset.sum_add_distrib,
            ← Finset.sum_subset Finset.subset_union_left (fun n _ hn => h1_out n hn),
            ← Finset.sum_subset Finset.subset_union_right (fun n _ hn => h2_out n hn),
            h1_sum, h2_sum]
    choose Ti hTi_out hTi_sum using fun i =>
      hsupp_tensor (φc.toLinearMap.lTensor W (W₀.toComodule.coact (bW i)))
    let S : Finset ℤ := Finset.univ.biUnion Ti
    refine ⟨S, fun n hn => ?_, ?_⟩
    · apply bW.ext; intro i
      have hni : n ∉ Ti i := fun hi => hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
      rw [hP_eq]
      exact hTi_out i n hni
    · apply bW.ext; intro i
      rw [LinearMap.sum_apply, LinearMap.id_apply]
      simp_rw [hP_eq]
      have hsub : Ti i ⊆ S := Finset.subset_biUnion_of_mem Ti (Finset.mem_univ i)
      rw [← Finset.sum_subset hsub (fun n _ hni => hTi_out i n hni), hTi_sum i]
      have hc : (Coalgebra.counit (R := k) (A := GmHopf k)).lTensor W
          (φc.toLinearMap.lTensor W (W₀.toComodule.coact (bW i))) =
          (Coalgebra.counit (R := k) (A := A)).lTensor W (W₀.toComodule.coact (bW i)) := by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        congr 2; exact φc.counit_comp
      rw [hc]
      exact LinearMap.congr_fun W₀.toComodule.counit (bW i)
  obtain ⟨S, hS_out, hS_sum⟩ := hW_fin_supp
  -- Key relation: for `u ∈ uniSubgroup k k c` (`polyT ψ = orbitHom c u`, `evalZeroT ψ = ε`),
  -- let `L := W₀.toComodule.toAutHom u`! For all `m, n : ℤ`:
  -- `P m ∘ₗ L ∘ₗ P n = act (fn m ⋆ u ⋆ fn n)`!
  -- And what is `(fn m ⋆ u ⋆ fn n)` vs `(orbitHom k k c u).coeff (m - n)`?!
  -- Actually, compute `P m ∘ₗ act (coeffL (m - n) ∘ₗ (orbitHom k k c u)) ∘ₗ P n`!!
  -- Since `orbitHom k k c u = cocharT c * u * (cocharT c)⁻¹`:
  -- `((orbitHom k k c u).ofConv a).coeff q = ∑_{a, b, c} ...`!
  -- Wait: use `hact_mul` directly on `f_orbit q := coeffL q ∘ₗ (orbitHom k k c u).ofConv.toLinearMap`!
  -- Let's compute `fn m ⋆ f_orbit q ⋆ fn n`? NO, even simpler:
  -- For ANY `t : kˣ`, `W₀.toComodule.toAutHom (c(t)) = ∑ n ∈ S, (t : k)^n • P n`!
  -- And `W₀.toComodule.toAutHom (c(t) * u * c(t)⁻¹) = (∑ m ∈ S, t^m • P m) ∘ L ∘ (∑ n ∈ S, t^{-n} • P n)`
  -- `= ∑ m ∈ S, ∑ n ∈ S, t^{m - n} • (P m ∘ L ∘ P n)`!
  -- On the other hand, `polyT ψ = orbitHom c u` gives for EVERY `t : kˣ`:
  -- `W₀.toComodule.toAutHom (c(t) * u * c(t)⁻¹) = act (aeval (t : k) ∘ ψ)`!
  obtain ⟨ψ, hψ_zero, hψ_poly⟩ := hu
  -- Define `ψr r : A →ₗ[k] k` = `r`-th polynomial coefficient of `ψ`!
  let ψr : ℕ → (A →ₗ[k] k) := fun r =>
    { toFun := fun a => (ψ.ofConv a).coeff r
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c a => by
        change (ψ.ofConv (c • a)).coeff r = c * (ψ.ofConv a).coeff r
        rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] }
  have hψ0 : ψr 0 = Coalgebra.counit (R := k) := by
    apply LinearMap.ext; intro a
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.mp hψ_zero)) a
    rw [convPost_ofConv_apply] at h
    simpa [ψr, evalZeroT, Polynomial.coeff_zero_eq_eval_zero] using h
  -- Evaluate `hψ_poly` at ANY `t : kˣ` using `GmHopf.evalUnit k t`!
  let evT : kˣ → (GmHopf k →ₐ[k] k) := fun t => GmHopf.evalUnit k t
  let ct : kˣ → WithConv (A →ₐ[k] k) := fun t => convPost k A (evT t) (cocharT k k c)
  have hct_act : ∀ t : kˣ, (W₀.toComodule.toAutHom (ct t)).toLinearMap =
      ∑ n ∈ S, ((t : k) ^ n) • P n := by
    intro t
    apply bW.ext; intro i
    have hcomp_t : ∀ z : W ⊗[k] GmHopf k,
        (∀ n ∉ S, (TensorProduct.rid k W).toLinearMap ((coeffL n).lTensor W z) = 0) →
        (TensorProduct.rid k W).toLinearMap ((evT t).toLinearMap.lTensor W z) =
          ∑ n ∈ S, ((t : k) ^ n) • (TensorProduct.rid k W).toLinearMap ((coeffL n).lTensor W z) := by
      intro z hz
      have hgen : ∀ z' : W ⊗[k] GmHopf k, ∃ T : Finset ℤ,
          (∀ n ∉ T, (TensorProduct.rid k W).toLinearMap ((coeffL n).lTensor W z') = 0) ∧
          (TensorProduct.rid k W).toLinearMap ((evT t).toLinearMap.lTensor W z') =
            ∑ n ∈ T, ((t : k) ^ n) • (TensorProduct.rid k W).toLinearMap ((coeffL n).lTensor W z') := by
        intro z'
        induction z' using TensorProduct.inductionOn with
        | tmul x f =>
          refine ⟨f.coeff.support, fun n hn => ?_, ?_⟩
          · simp only [LinearMap.lTensor_tmul]
            change f.coeff n • x = 0
            rw [Finsupp.notMem_support_iff.mp hn, zero_smul]
          · simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
              AlgHom.toLinearMap_apply]
            conv_lhs => rw [gmHopf_as_sum f]
            rw [map_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun n _ => ?_
            change (GmHopf.evalUnit k t (AddMonoidAlgebra.single n (f.coeff n))) • x =
              ((t : k) ^ n) • (f.coeff n • x)
            rw [gmEvalUnit_single, smul_smul, mul_comm]
        | add z₁ z₂ h₁ h₂ =>
          obtain ⟨T₁, h1o, h1s⟩ := h₁
          obtain ⟨T₂, h2o, h2s⟩ := h₂
          refine ⟨T₁ ∪ T₂, fun n hn => ?_, ?_⟩
          · rw [Finset.mem_union, not_or] at hn
            rw [map_add, map_add, h1o n hn.1, h2o n hn.2, add_zero]
          · simp_rw [map_add, smul_add]
            rw [Finset.sum_add_distrib,
              ← Finset.sum_subset Finset.subset_union_left (fun n _ hn => by rw [h1o n hn, smul_zero]),
              ← Finset.sum_subset Finset.subset_union_right (fun n _ hn => by rw [h2o n hn, smul_zero]),
              h1s, h2s]
      obtain ⟨T, hTo, hTs⟩ := hgen z
      rw [hTs]
      rw [Finset.sum_subset Finset.subset_union_left (fun n _ hn => by rw [hTo n hn, smul_zero]),
        ← Finset.sum_subset Finset.subset_union_right (fun n _ hn => by rw [hz n hn, smul_zero])]
    have hct_eq : (ct t).ofConv.toLinearMap = (evT t).toLinearMap ∘ₗ φc.toLinearMap := by
      apply LinearMap.ext; intro a
      dsimp only [ct]
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, convPost_ofConv_apply, cocharT_k_ofConv]
      rfl
    rw [← hact_aut, LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, hP_eq]
    change (TensorProduct.rid k W).toLinearMap ((ct t).ofConv.toLinearMap.lTensor W (W₀.toComodule.coact (bW i))) = _
    rw [hct_eq, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact hcomp_t (φc.toLinearMap.lTensor W (W₀.toComodule.coact (bW i))) (fun n hn => by
      have := LinearMap.congr_fun (hS_out n hn) (bW i)
      rwa [hP_eq] at this)
  have hct_inv_act : ∀ t : kˣ, (W₀.toComodule.toAutHom (ct t)⁻¹).toLinearMap =
      ∑ n ∈ S, ((t : k) ^ (-n)) • P n := by
    intro t
    have hinv : (ct t)⁻¹ = ct t⁻¹ := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      change (ct t).ofConv (HopfAlgebra.antipode k a) = (ct t⁻¹).ofConv a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, cocharT_k_ofConv, cocharT_k_ofConv,
        bialgHom_map_antipode φc a]
      have hanti : ∀ z : GmHopf k, evT t (HopfAlgebra.antipode k z) = evT t⁻¹ z := fun z => by
        induction z using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | single n r =>
          have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, map_smul, map_smul]
          congr 1
          simp only [evT, AddMonoidAlgebra.antipode_single, HopfAlgebra.antipode_one,
            gmEvalUnit_single, Units.val_inv_eq_inv_val]
          rw [zpow_neg, inv_zpow]
      exact hanti (φc a)
    rw [hinv, hct_act t⁻¹]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [zpow_neg]
  -- Now compare `P m ∘ₗ (c(t) * u * c(t)⁻¹) ∘ₗ P n` on both sides for every `t : kˣ`!
  let L : W →ₗ[k] W := (W₀.toComodule.toAutHom u).toLinearMap
  have hconj_t : ∀ (t : kˣ) (m n : ℤ),
      ((t : k) ^ (m - n)) • (P m ∘ₗ L ∘ₗ P n) =
        P m ∘ₗ act ((Polynomial.aeval (t : k)).toLinearMap ∘ₗ ψ.ofConv.toLinearMap) ∘ₗ P n := by
    intro t m n
    have hev_orb : convPost k A (evT t) (orbitHom k k c u) = ct t * u * (ct t)⁻¹ := by
      dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_mul, map_mul, map_inv]
      congr 2
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply]
      change GmHopf.evalUnit k t (algebraMap k (GmHopf k) (u.ofConv a)) = u.ofConv a
      exact AlgHom.commutes (GmHopf.evalUnit k t) (u.ofConv a)
    have hev_ψ : (convPost k A (evT t) (convPost k A (polyT k k) ψ)).ofConv.toLinearMap =
        (Polynomial.aeval (t : k)).toLinearMap ∘ₗ ψ.ofConv.toLinearMap := by
      apply LinearMap.ext; intro a
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, convPost_ofConv_apply]
      exact gmEvalUnit_polyToLaurent t (ψ.ofConv a)
    have hact_eq : (W₀.toComodule.toAutHom (ct t * u * (ct t)⁻¹)).toLinearMap =
        act ((Polynomial.aeval (t : k)).toLinearMap ∘ₗ ψ.ofConv.toLinearMap) := by
      rw [← hev_orb, ← hψ_poly, ← hact_aut, hev_ψ]
    rw [← hact_eq, map_mul, map_mul]
    change _ = P m ∘ₗ ((W₀.toComodule.toAutHom (ct t)).toLinearMap ∘ₗ L ∘ₗ
      (W₀.toComodule.toAutHom (ct t)⁻¹).toLinearMap) ∘ₗ P n
    rw [hct_act t, hct_inv_act t]
    have hLsum : P m ∘ₗ (∑ m' ∈ S, ((t : k) ^ m') • P m') =
        if m ∈ S then ((t : k) ^ m) • P m else 0 := by
      change P m * (∑ m' ∈ S, ((t : k) ^ m') • P m') = _
      rw [Finset.mul_sum]
      change ∑ m' ∈ S, P m ∘ₗ (((t : k) ^ m') • P m') = _
      simp_rw [LinearMap.comp_smul, hP_proj]
      by_cases hm : m ∈ S
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single m (fun m' _ hm' => by simp [Ne.symm hm']) (fun h => absurd hm h)]
        simp
      · simp only [hm, ↓reduceIte]
        exact Finset.sum_eq_zero fun m' hm' => by simp [show m ≠ m' from fun h => hm (h ▸ hm')]
    have hRsum : (∑ n' ∈ S, ((t : k) ^ (-n')) • P n') ∘ₗ P n =
        if n ∈ S then ((t : k) ^ (-n)) • P n else 0 := by
      change (∑ n' ∈ S, ((t : k) ^ (-n')) • P n') * P n = _
      rw [Finset.sum_mul]
      change ∑ n' ∈ S, (((t : k) ^ (-n')) • P n') ∘ₗ P n = _
      simp_rw [LinearMap.smul_comp, hP_proj]
      by_cases hn : n ∈ S
      · simp only [hn, ↓reduceIte]
        rw [Finset.sum_eq_single n (fun n' _ hn' => by simp [hn']) (fun h => absurd hn h)]
        simp
      · simp only [hn, ↓reduceIte]
        exact Finset.sum_eq_zero fun n' hn' => by simp [show n' ≠ n from fun h => hn (h ▸ hn')]
    have hassoc : P m ∘ₗ ((∑ m' ∈ S, ((t : k) ^ m') • P m') ∘ₗ L ∘ₗ
        (∑ n' ∈ S, ((t : k) ^ (-n')) • P n')) ∘ₗ P n =
      (P m ∘ₗ (∑ m' ∈ S, ((t : k) ^ m') • P m')) ∘ₗ L ∘ₗ
        ((∑ n' ∈ S, ((t : k) ^ (-n')) • P n') ∘ₗ P n) := by
      apply LinearMap.ext; intro w; rfl
    rw [hassoc, hLsum, hRsum]
    by_cases hm : m ∈ S
    · by_cases hn : n ∈ S
      · simp only [hm, hn, ↓reduceIte, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
          zpow_sub₀ t.ne_zero, zpow_neg]
        rw [div_eq_mul_inv, mul_comm]
      · simp only [hn, ↓reduceIte, hS_out n hn, smul_zero, LinearMap.comp_zero]
    · simp only [hm, ↓reduceIte, hS_out m hm, smul_zero, LinearMap.zero_comp]
  -- Express RHS of `hconj_t` as a polynomial in `t`: pick a uniform degree bound `D : ℕ` for `ψ` on `W`!
  have hpoly_rhs : ∃ D : ℕ, ∀ (t : kˣ),
      act ((Polynomial.aeval (t : k)).toLinearMap ∘ₗ ψ.ofConv.toLinearMap) =
        ∑ r ∈ Finset.range (D + 1), ((t : k) ^ r) • act (ψr r) := by
    have hstrong : ∀ z' : W ⊗[k] A, ∃ d : ℕ, ∀ d' ≥ d, ∀ t' : k,
        (TensorProduct.rid k W).toLinearMap
          (((Polynomial.aeval t').toLinearMap ∘ₗ ψ.ofConv.toLinearMap).lTensor W z') =
        ∑ r ∈ Finset.range (d' + 1), (t' ^ r) •
          (TensorProduct.rid k W).toLinearMap ((ψr r).lTensor W z') := by
      intro z'
      induction z' using TensorProduct.inductionOn with
      | tmul x a =>
        refine ⟨(ψ.ofConv a).natDegree, fun d' hd' t' => ?_⟩
        simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
          LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap k k)
          (lt_of_le_of_lt hd' (Nat.lt_succ_self d')), Finset.sum_smul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [ψr, smul_smul, mul_comm]
      | add u₁ u₂ hu₁ hu₂ =>
        obtain ⟨e₁, he₁⟩ := hu₁
        obtain ⟨e₂, he₂⟩ := hu₂
        refine ⟨max e₁ e₂, fun d' hd' t' => ?_⟩
        simp_rw [map_add, smul_add]
        rw [Finset.sum_add_distrib, he₁ d' (le_trans (le_max_left _ _) hd'),
          he₂ d' (le_trans (le_max_right _ _) hd')]
    choose di hdi using fun i => hstrong (W₀.toComodule.coact (bW i))
    let D : ℕ := Finset.univ.sup di
    refine ⟨D, fun t => ?_⟩
    apply bW.ext; intro i
    rw [LinearMap.sum_apply]
    exact hdi i D (Finset.le_sup (Finset.mem_univ i)) (t : k)
  obtain ⟨D, hD⟩ := hpoly_rhs
  -- Now compare polynomials over the infinite field `k`!
  have hlt_zero : ∀ m n : ℤ, m < n → P m ∘ₗ L ∘ₗ P n = 0 := by
    intro m n hmn
    have hk : ∃ k' : ℕ, 0 < k' ∧ n - m = (k' : ℤ) := ⟨(n - m).toNat, by omega, by omega⟩
    obtain ⟨k', hk'_pos, hk'_eq⟩ := hk
    apply LinearMap.ext; intro w
    apply bW.repr.injective; ext i
    let cL : k := bW.coord i ((P m ∘ₗ L ∘ₗ P n) w)
    let cR : ℕ → k := fun r => bW.coord i ((P m ∘ₗ act (ψr r) ∘ₗ P n) w)
    let poly : Polynomial k :=
      (∑ r ∈ Finset.range (D + 1), Polynomial.C (cR r) * Polynomial.X ^ (r + k')) - Polynomial.C cL
    have hpoly_zero : poly = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (poly.roots.toFinset ∪ {0})
      have hx0 : x ≠ 0 := fun h => hx (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hxr : x ∉ poly.roots.toFinset := fun h => hx (Finset.mem_union_left _ h)
      have heval_ne : poly.eval x ≠ 0 := fun h =>
        hxr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h))
      apply heval_ne
      let tx : kˣ := Units.mk0 x hx0
      have h1 := congrArg (fun f : W →ₗ[k] W => bW.coord i (f w)) (hconj_t tx m n)
      have hsum_end : P m ∘ₗ (∑ r ∈ Finset.range (D + 1), ((tx : k) ^ r) • act (ψr r)) ∘ₗ P n =
          ∑ r ∈ Finset.range (D + 1), ((tx : k) ^ r) • (P m ∘ₗ act (ψr r) ∘ₗ P n) := by
        change P m * ((∑ r ∈ Finset.range (D + 1), ((tx : k) ^ r) • act (ψr r)) * P n) = _
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change P m ∘ₗ (((tx : k) ^ r) • act (ψr r)) ∘ₗ P n = ((tx : k) ^ r) • (P m ∘ₗ act (ψr r) ∘ₗ P n)
        simp [LinearMap.smul_comp, LinearMap.comp_smul]
      rw [hD tx, hsum_end] at h1
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_eq_mul] at h1
      have hmul := congrArg (x ^ k' * ·) h1
      have hpow_cancel : x ^ k' * (tx : k) ^ (m - n) = 1 := by
        have hmne : m - n = -(k' : ℤ) := by omega
        rw [hmne, zpow_neg, zpow_natCast]
        exact mul_inv_cancel₀ (pow_ne_zero k' hx0)
      rw [← mul_assoc, hpow_cancel, one_mul, Finset.mul_sum] at hmul
      dsimp only [poly]
      rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, ← Polynomial.coe_evalRingHom,
        map_sum]
      change _ = bW.coord i ((P m ∘ₗ L ∘ₗ P n) w)
      rw [hmul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_add]
      change cR r * (x ^ r * x ^ k') = x ^ k' * (x ^ r * cR r)
      ring
    have hcoeff0 := congrArg (fun p : Polynomial k => p.coeff 0) hpoly_zero
    dsimp only [poly] at hcoeff0
    rw [Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_C_zero,
      poly_finset_sum_coeff_k] at hcoeff0
    have hsum0 : (∑ r ∈ Finset.range (D + 1), (Polynomial.C (cR r) * Polynomial.X ^ (r + k')).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [show 0 ≠ r + k' by omega]
    rw [hsum0, zero_sub, neg_eq_zero] at hcoeff0
    simpa [cL, Module.Basis.coord_apply] using hcoeff0
  have heq_id : ∀ n : ℤ, P n ∘ₗ L ∘ₗ P n = P n := by
    intro n
    apply LinearMap.ext; intro w
    apply bW.repr.injective; ext i
    let cL : k := bW.coord i ((P n ∘ₗ L ∘ₗ P n) w)
    let cR : ℕ → k := fun r => bW.coord i ((P n ∘ₗ act (ψr r) ∘ₗ P n) w)
    let poly : Polynomial k :=
      (∑ r ∈ Finset.range (D + 1), Polynomial.C (cR r) * Polynomial.X ^ r) - Polynomial.C cL
    have hpoly_zero : poly = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (poly.roots.toFinset ∪ {0})
      have hx0 : x ≠ 0 := fun h => hx (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hxr : x ∉ poly.roots.toFinset := fun h => hx (Finset.mem_union_left _ h)
      have heval_ne : poly.eval x ≠ 0 := fun h =>
        hxr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h))
      apply heval_ne
      let tx : kˣ := Units.mk0 x hx0
      have h1 := congrArg (fun f : W →ₗ[k] W => bW.coord i (f w)) (hconj_t tx n n)
      have hsum_end : P n ∘ₗ (∑ r ∈ Finset.range (D + 1), ((tx : k) ^ r) • act (ψr r)) ∘ₗ P n =
          ∑ r ∈ Finset.range (D + 1), ((tx : k) ^ r) • (P n ∘ₗ act (ψr r) ∘ₗ P n) := by
        change P n * ((∑ r ∈ Finset.range (D + 1), ((tx : k) ^ r) • act (ψr r)) * P n) = _
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change P n ∘ₗ (((tx : k) ^ r) • act (ψr r)) ∘ₗ P n = ((tx : k) ^ r) • (P n ∘ₗ act (ψr r) ∘ₗ P n)
        simp [LinearMap.smul_comp, LinearMap.comp_smul]
      rw [sub_self, zpow_zero, one_smul, hD tx, hsum_end] at h1
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_eq_mul] at h1
      dsimp only [poly]
      rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, ← Polynomial.coe_evalRingHom,
        map_sum]
      change _ = bW.coord i ((P n ∘ₗ L ∘ₗ P n) w)
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      change cR r * x ^ r = x ^ r * cR r
      ring
    have hcoeff0 := congrArg (fun p : Polynomial k => p.coeff 0) hpoly_zero
    dsimp only [poly] at hcoeff0
    rw [Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_C_zero,
      poly_finset_sum_coeff_k] at hcoeff0
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff0
    rw [Finset.sum_eq_single 0 (fun r _ hr => by simp [Ne.symm hr])
      (fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ D)) h)] at hcoeff0
    simp only [↓reduceIte] at hcoeff0
    have h0 : cL = cR 0 := (sub_eq_zero.mp hcoeff0).symm
    have hcR0 : cR 0 = bW.coord i (P n w) := by
      dsimp only [cR]
      rw [hψ0, hact_counit, LinearMap.id_comp, hP_proj]
      simp
    simpa [cL, Module.Basis.coord_apply] using h0.trans hcR0
  -- Deduce `IsNilpotent (L - 1)`!
  let N : Module.End k W := L - LinearMap.id
  have hN_strict : ∀ m n : ℤ, m ≤ n → P m ∘ₗ N ∘ₗ P n = 0 := by
    intro m n hmn
    dsimp only [N]
    rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp]
    rcases lt_or_eq_of_le hmn with hlt | rfl
    · rw [hlt_zero m n hlt, hP_proj m n, ite_eq_right (fun h => absurd h (ne_of_lt hlt))]
      apply LinearMap.ext; intro w; simp
    · rw [heq_id m, hP_proj m m]
      simp only [↓reduceIte]
      apply LinearMap.ext; intro w; simp
  have hN_pow : ∀ (d : ℕ) (m n : ℤ), m < n + (d : ℤ) → P m ∘ₗ (N ^ d) ∘ₗ P n = 0 := by
    intro d
    induction d with
    | zero =>
      intro m n hmn
      rw [pow_zero]
      change P m ∘ₗ LinearMap.id ∘ₗ P n = 0
      rw [LinearMap.id_comp, hP_proj]
      simp [show m ≠ n by omega]
    | succ d ih =>
      intro m n hmn
      rw [pow_succ']
      have hmid : P m ∘ₗ (N * N ^ d) ∘ₗ P n =
          ∑ q ∈ S, (P m ∘ₗ N ∘ₗ P q) ∘ₗ (P q ∘ₗ (N ^ d) ∘ₗ P n) := by
        have h1 : ∀ q : ℤ, (P m ∘ₗ N ∘ₗ P q) ∘ₗ (P q ∘ₗ (N ^ d) ∘ₗ P n) =
            P m * (N * (P q * ((N ^ d) * P n))) := fun q => by
          apply LinearMap.ext; intro w
          change P m (N (P q (P q ((N ^ d) (P n w))))) = P m (N (P q ((N ^ d) (P n w))))
          have hp := LinearMap.congr_fun (hP_proj q q) ((N ^ d) (P n w))
          simp only [↓reduceIte] at hp
          exact congrArg (fun v => P m (N v)) hp
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hS_sum]
        rfl
      rw [hmid]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hmq : m ≤ q
      · rw [hN_strict m q hmq, LinearMap.zero_comp]
      · rw [ih q n (by omega), LinearMap.comp_zero]
  let M : ℕ := (∑ q ∈ S, q.natAbs) * 2 + 1
  have hNM : N ^ M = 0 := by
    have hsplit : N ^ M = ∑ m ∈ S, ∑ n ∈ S, P m ∘ₗ (N ^ M) ∘ₗ P n := by
      change N ^ M = ∑ m ∈ S, ∑ n ∈ S, P m * ((N ^ M) * P n)
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hS_sum]
      change N ^ M = LinearMap.id * (N ^ M * LinearMap.id)
      apply LinearMap.ext; intro w; rfl
    rw [hsplit]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    apply hN_pow M m n
    have hm_le : m.natAbs ≤ ∑ q ∈ S, q.natAbs := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    have hn_le : n.natAbs ≤ ∑ q ∈ S, q.natAbs := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
    omega
  exact ⟨M, hNM⟩

/-- **Unipotence of `U_G(c)`**: for any reduced finite-type Hopf algebra `A` over `k = k̄` and
any cocharacter `c : 𝔾_m → G`, `U_G(c) = Spec (A ⧸ dynamicUnipotentIdeal k A c)` is a unipotent
algebraic group (`IsUnipotent k (dynamicUnipotentScheme k A c).carrier`)! -/
theorem isUnipotent_dynamicUnipotent [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsUnipotent k ((Spec ↧(A ⧸ dynamicUnipotentIdeal k A c)).asOver (Spec ↧k)) := by
  let IU := dynamicUnipotentIdeal k A c
  have _ : Algebra.FiniteType k (A ⧸ IU) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IU) Ideal.Quotient.mk_surjective
  have _ : _root_.IsReduced (A ⧸ IU) := isReduced_dynamicUnipotent c
  rw [isUnipotent_iff_forall_isUnipotentPoint]
  intro uQ
  let π : A →ₐc[k] (A ⧸ IU) := Bialgebra.Quotient.mkBialgHom IU
  let u : WithConv (A →ₐ[k] k) := WithConv.toConv (uQ.ofConv.comp π.toAlgHom)
  have hu_kills : KillsIdeal k A IU u := fun x hx => by
    change uQ.ofConv (Ideal.Quotient.mk IU x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hu_unip : IsUnipotentPoint u :=
    isUnipotentPoint_of_mem_uniSubgroup c ((killsIdeal_unipotent_iff k u).mp hu_kills)
  -- Push unipotence along the surjective bialgebra hom `π` (actually `uQ ↦ u` is injective on points,
  -- and `jordan_map_bialgHom π uQ` gives `uQ = jordanUnipotent uQ` from `u = jordanUnipotent u`!)
  have hmap := (jordan_map_bialgHom π uQ).2
  have hpush_inj : ∀ g₁ g₂ : WithConv ((A ⧸ IU) →ₐ[k] k),
      WithConv.toConv (g₁.ofConv.comp π.toAlgHom) = WithConv.toConv (g₂.ofConv.comp π.toAlgHom) →
      g₁ = g₂ := fun g₁ g₂ h => by
    apply WithConv.ext; apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
  exact hpush_inj uQ (jordanUnipotent uQ) (hu_unip.trans hmap)

end DynamicUnipotentConnected

/-! ### Section 4: Lie Algebra Weight Decomposition & Dimension Sums -/

section LieWeightDecomposition

open scoped MonObj

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Helper: `cocharAlg k c.neg = (GmHopf.powAlgHom k (-1)).comp (cocharAlg k c)`. -/
lemma cocharAlg_neg (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    cocharAlg k c.neg = (GmHopf.powAlgHom k (-1)).comp (cocharAlg k c) := by
  apply WithConv.toConv_injective
  apply (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).injective
  rw [mapMulEquiv_cocharAlg]
  have h1 : Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)
      (WithConv.toConv ((GmHopf.powAlgHom k (-1)).comp (cocharAlg k c))) =
      Gm.powHom k (-1) ≫ Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)
        (WithConv.toConv (cocharAlg k c)) := by
    ext1
    change Spec.map (CommRingCat.ofHom ((GmHopf.powAlgHom k (-1)).comp (cocharAlg k c)).toRingHom) =
      Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom k (-1)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (cocharAlg k c).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [h1, mapMulEquiv_cocharAlg]
  rfl

/-- Inversion `k`-algebra map `GmHopf T →ₐ[k] GmHopf T` sending `T^n ↦ T^(-n)`. -/
noncomputable def gmInvAlgHom (k T : Type u) [CommRing k] [CommRing T] [Algebra k T] :
    GmHopf T →ₐ[k] GmHopf T :=
  AddMonoidAlgebra.liftNCAlgHom (AddMonoidAlgebra.singleZeroAlgHom (R := k) (A := T))
    { toFun := fun n => AddMonoidAlgebra.single (-Multiplicative.toAdd n) (1 : T)
      map_one' := by
        change AddMonoidAlgebra.single (-(0 : ℤ)) (1 : T) = 1
        rw [neg_zero, ← AddMonoidAlgebra.one_def]
      map_mul' := fun m₁ m₂ => by
        change AddMonoidAlgebra.single (-(Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) (1 : T) =
          AddMonoidAlgebra.single (-Multiplicative.toAdd m₁) (1 : T) *
            AddMonoidAlgebra.single (-Multiplicative.toAdd m₂) (1 : T)
        rw [AddMonoidAlgebra.single_mul_single, one_mul, neg_add] }
    (fun _ _ => Commute.all _ _)

lemma gmInvAlgHom_single {k T : Type u} [CommRing k] [CommRing T] [Algebra k T]
    (n : ℤ) (t : T) :
    gmInvAlgHom k T (AddMonoidAlgebra.single n t) = AddMonoidAlgebra.single (-n) t := by
  simp only [gmInvAlgHom, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  change AddMonoidAlgebra.single (0 : ℤ) t * AddMonoidAlgebra.single (-n) (1 : T) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma gmInvAlgHom_coeff {k T : Type u} [CommRing k] [CommRing T] [Algebra k T]
    (f : GmHopf T) (n : ℤ) :
    (gmInvAlgHom k T f).coeff n = f.coeff (-n) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, h₁, h₂]
  | single m t =>
    rw [gmInvAlgHom_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : n = -m
    · subst h; simp
    · have h' : -n ≠ m := fun heq => h (by omega)
      rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h']

/-- `orbitHom` for `-c` is obtained by composing `orbitHom` for `c` with `gmInvAlgHom` (`T ↦ T⁻¹`)! -/
lemma orbitHom_neg (T : Type u) [CommRing T] [Algebra k T]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (g : WithConv (A →ₐ[k] T)) :
    orbitHom k T c.neg g = convPost k A (gmInvAlgHom k T) (orbitHom k T c g) := by
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv]
  have hchar : cocharT k T c.neg = convPost k A (gmInvAlgHom k T) (cocharT k T c) := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (cocharAlg k c.neg a) =
      gmInvAlgHom k T (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (cocharAlg k c a))
    rw [cocharAlg_neg, AlgHom.comp_apply]
    have hcomp : (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T)).comp (GmHopf.powAlgHom k (-1)) =
        (gmInvAlgHom k T).comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T)) := by
      apply GmHopf.algHom_ext k
      simp only [AlgHom.comp_apply, GmHopf.powAlgHom_T_one]
      change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) =
        gmInvAlgHom k T (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (AddMonoidAlgebra.single (1 : ℤ) (1 : k)))
      rw [AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.mapAlgHom_single, map_one, gmInvAlgHom_single]
    exact AlgHom.congr_fun hcomp (cocharAlg k c a)
  have hconst : convPost k A (laurentConst k T) g =
      convPost k A (gmInvAlgHom k T) (convPost k A (laurentConst k T) g) := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
    change AddMonoidAlgebra.single (0 : ℤ) (g.ofConv a) =
      gmInvAlgHom k T (AddMonoidAlgebra.single (0 : ℤ) (g.ofConv a))
    rw [gmInvAlgHom_single, neg_zero]
  rw [hchar, ← hconst]

/-- **Negation identity for `dynCoeff`**: `dynCoeff k c.neg n a = dynCoeff k c (-n) a`! -/
lemma dynCoeff_neg (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (a : A) :
    dynCoeff k c.neg n a = dynCoeff k c (-n) a := by
  change ((orbitHom k A c.neg (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff n =
    ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff (-n)
  rw [orbitHom_neg, convPost_ofConv_apply, gmInvAlgHom_coeff]

/-- **Completeness of `dynCoeff`**: summing `dynCoeff k c n a` over all `n` in the support of the
universal orbit recovers `a`! -/
lemma dynCoeff_sum (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (a : A) :
    ∑ n ∈ ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support,
      dynCoeff k c n a = a := by
  let ev1 : GmHopf A →ₐ[k] A :=
    AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k A) (1 : Multiplicative ℤ →* A)
      (fun _ _ => Commute.all _ _)
  have hev1_single : ∀ (n : ℤ) (x : A), ev1 (AddMonoidAlgebra.single n x) = x := fun n x => by
    change AddMonoidAlgebra.liftNC (AlgHom.id k A).toRingHom (1 : Multiplicative ℤ →* A)
      (AddMonoidAlgebra.single n x) = x
    rw [AddMonoidAlgebra.liftNC_single]
    simp
  have hev1_orb : convPost k A ev1 (orbitHom k A c (WithConv.toConv (AlgHom.id k A))) =
      WithConv.toConv (AlgHom.id k A) := by
    dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv]
    have hc1 : convPost k A ev1 (cocharT k A c) = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply, cocharT_ofConv_eq]
      have hcomp : ev1.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A)) =
          (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k (GmHopf k)) := by
        apply AddMonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro n
          change ev1 (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A)
              (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : k))) =
            algebraMap k A (Coalgebra.counit (R := k) (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : k)))
          rw [AddMonoidAlgebra.mapAlgHom_single, map_one, hev1_single, AddMonoidAlgebra.counit_single,
            Bialgebra.counit_one, map_one]
        · exact Subsingleton.elim _ _
      rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
      change algebraMap k A (Coalgebra.counit (R := k) (cocharBialgHom c x)) =
        algebraMap k A (Coalgebra.counit (R := k) x)
      have hc := LinearMap.congr_fun (cocharBialgHom c).counit_comp x
      simp only [LinearMap.comp_apply] at hc
      exact congrArg (algebraMap k A) hc
    have hid : convPost k A ev1 (convPost k A (laurentConst k A) (WithConv.toConv (AlgHom.id k A))) =
        WithConv.toConv (AlgHom.id k A) := by
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply, convPost_ofConv_apply]
      exact hev1_single 0 x
    rw [hc1, hid, one_mul, inv_one, mul_one]
  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hev1_orb) a
  rw [convPost_ofConv_apply] at h1
  have hsum : ∀ f : GmHopf A, ev1 f = ∑ n ∈ f.coeff.support, f.coeff n := fun f => by
    have hfa : f = ∑ n ∈ f.coeff.support, AddMonoidAlgebra.single n (f.coeff n) := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
      have hs : ∀ (s : Finset ℤ) (g : ℤ → GmHopf A),
          (∑ n ∈ s, g n).coeff q = ∑ n ∈ s, (g n).coeff q := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, add_apply, ih]
      rw [hs]
      simp_rw [AddMonoidAlgebra.coeff_single]
      by_cases hq : q ∈ f.coeff.support
      · rw [Finset.sum_eq_single q (fun n _ hnq => Finsupp.single_eq_of_ne (Ne.symm hnq))
          (fun h => absurd hq h), Finsupp.single_eq_same]
      · rw [Finsupp.notMem_support_iff.mp hq]
        exact (Finset.sum_eq_zero fun n hn =>
          Finsupp.single_eq_of_ne (fun h : q = n => hq (h ▸ hn))).symm
    conv_lhs => rw [hfa]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => hev1_single n _
  rw [hsum] at h1
  exact h1

/-- **Idempotence & orthogonality of `dynCoeff`**:
`dynCoeff k c n (dynCoeff k c m a) = if m = n then dynCoeff k c m a else 0`! -/
lemma dynCoeff_comp (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (m n : ℤ) (a : A) :
    dynCoeff k c n (dynCoeff k c m a) = if m = n then dynCoeff k c m a else 0 := by
  let R₁ := GmHopf A
  let R₂ := GmHopf R₁
  let idA : WithConv (A →ₐ[k] A) := WithConv.toConv (AlgHom.id k A)
  let orbA : WithConv (A →ₐ[k] R₁) := orbitHom k A c idA
  -- Define `mulTT : GmHopf A →ₐ[k] GmHopf (GmHopf A)` sending `single q x ↦ single q (single q x)`!
  let τ₁ : R₁ →ₐ[k] R₂ := AddMonoidAlgebra.singleZeroAlgHom
  let τ₂ : R₁ →ₐ[k] R₂ := AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
  let mulTTG : Multiplicative ℤ →* R₂ :=
    { toFun := fun q => AddMonoidAlgebra.single (Multiplicative.toAdd q)
        (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : A))
      map_one' := by
        change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : A)) = 1
        rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
      map_mul' := fun m₁ m₂ => by
        change AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)
          (AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) (1 : A)) =
          AddMonoidAlgebra.single (Multiplicative.toAdd m₁)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₁) (1 : A)) *
          AddMonoidAlgebra.single (Multiplicative.toAdd m₂)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₂) (1 : A))
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul] }
  let mulTT : R₁ →ₐ[k] R₂ :=
    AddMonoidAlgebra.liftNCAlgHom (τ₁.comp (laurentConst k A)) mulTTG (fun _ _ => Commute.all _ _)
  have hmulTT_single : ∀ (q : ℤ) (x : A),
      mulTT (AddMonoidAlgebra.single q x) = AddMonoidAlgebra.single q (AddMonoidAlgebra.single q x) := by
    intro q x
    change AddMonoidAlgebra.liftNC (τ₁.comp (laurentConst k A)).toRingHom mulTTG
      (AddMonoidAlgebra.single q x) = _
    rw [AddMonoidAlgebra.liftNC_single]
    change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) x) *
      AddMonoidAlgebra.single q (AddMonoidAlgebra.single q (1 : A)) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
      zero_add, mul_one]
  have hmulTT_coeff : ∀ (f : R₁), ((mulTT f).coeff m).coeff n = if m = n then f.coeff m else 0 := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add]
      conv_lhs => rw [AddMonoidAlgebra.coeff_add, add_apply,
        AddMonoidAlgebra.coeff_add, add_apply]
      rw [h₁, h₂, AddMonoidAlgebra.coeff_add, add_apply]
      split_ifs <;> simp
    | single q x =>
      rw [hmulTT_single, AddMonoidAlgebra.coeff_single]
      by_cases hmq : m = q
      · subst hmq
        rw [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single]
        by_cases hmn : m = n
        · subst hmn; simp
        · rw [Finsupp.single_eq_of_ne (Ne.symm hmn), ite_eq_right (fun h => absurd h hmn)]
      · rw [Finsupp.single_eq_of_ne hmq, AddMonoidAlgebra.coeff_zero, zero_apply]
        split_ifs
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hmq]
        · rfl
  -- Verify `orbitHom k R₁ c orbA = convPost k A mulTT orbA`!
  let φc := cocharBialgHom c
  have hmul_c : convPost k A mulTT (cocharT k A c) =
      convPost k A τ₂ (cocharT k A c) * convPost k A τ₁ (cocharT k A c) := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, cocharT_ofConv_eq]
    change mulTT (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A) (φc x)) =
      (Algebra.TensorProduct.lmul' k (S := R₂)).toLinearMap
        (TensorProduct.map (convPost k A τ₂ (cocharT k A c)).ofConv.toLinearMap
          (convPost k A τ₁ (cocharT k A c)).ofConv.toLinearMap (Coalgebra.comul (R := k) x))
    have h2 : (convPost k A τ₂ (cocharT k A c)).ofConv.toLinearMap =
        (τ₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A))).toLinearMap ∘ₗ φc.toLinearMap := by
      apply LinearMap.ext; intro y
      rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        convPost_ofConv_apply, cocharT_ofConv_eq]
      rfl
    have h1 : (convPost k A τ₁ (cocharT k A c)).ofConv.toLinearMap =
        (τ₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A))).toLinearMap ∘ₗ φc.toLinearMap := by
      apply LinearMap.ext; intro y
      rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        convPost_ofConv_apply, cocharT_ofConv_eq]
      rfl
    rw [h2, h1, TensorProduct.map_comp, LinearMap.comp_apply]
    have hcom := LinearMap.congr_fun φc.map_comp_comul x
    simp only [LinearMap.comp_apply] at hcom
    rw [hcom]
    have hlin : (mulTT.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A))).toLinearMap =
        (Algebra.TensorProduct.lmul' k (S := R₂)).toLinearMap ∘ₗ
          TensorProduct.map (τ₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A))).toLinearMap
            (τ₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A))).toLinearMap ∘ₗ
          Coalgebra.comul (R := k) := by
      apply AddMonoidAlgebra.lhom_ext'; intro q
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul]
      dsimp only [τ₁, τ₂]
      rw [AddMonoidAlgebra.mapAlgHom_single, map_one, hmulTT_single,
        AddMonoidAlgebra.mapAlgHom_single, map_one]
      change AddMonoidAlgebra.single q (AddMonoidAlgebra.single q (1 : A)) =
        AddMonoidAlgebra.single q (1 : R₁) *
          AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single q (1 : A))
      rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    exact LinearMap.congr_fun hlin (φc x)
  have horb_eq : orbitHom k R₁ c orbA = convPost k A mulTT orbA := by
    have hchar : cocharT k R₁ c = convPost k A τ₂ (cocharT k A c) := by
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply, cocharT_ofConv_eq, cocharT_ofConv_eq]
      have hcomp : AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R₁) =
          τ₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A)) := by
        apply AddMonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro q
          change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R₁)
              (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : k)) =
            τ₂ (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k A)
              (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : k)))
          dsimp only [τ₂]
          rw [AddMonoidAlgebra.mapAlgHom_single, map_one, AddMonoidAlgebra.mapAlgHom_single,
            map_one, AddMonoidAlgebra.mapAlgHom_single, map_one]
        · exact Subsingleton.elim _ _
      exact AlgHom.congr_fun hcomp (φc x)
    have hconst_orb : convPost k A (laurentConst k R₁) orbA = convPost k A τ₁ orbA := rfl
    have hmul_const : convPost k A mulTT (convPost k A (laurentConst k A) idA) =
        convPost k A τ₁ (convPost k A (laurentConst k A) idA) := by
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      exact hmulTT_single 0 x
    dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hchar, hconst_orb]
    dsimp only [orbA, orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hmul_c, hmul_const]
    group
  have hcoeff := congrArg (fun f : WithConv (A →ₐ[k] R₂) => ((f.ofConv a).coeff m).coeff n) horb_eq
  rw [orbitHom_coeff, orbitHom_coeff, convPost_ofConv_apply, hmulTT_coeff] at hcoeff
  exact hcoeff

/-- Weight-`n` projection `pdWeightProj c n` on `PointDerivation k A`, sending `D ↦ D ∘ dynCoeff k c n`! -/
noncomputable def pdWeightProj (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) :
    PointDerivation k A →ₗ[k] PointDerivation k A where
  toFun D :=
    { toLinearMap := D.toLinearMap ∘ₗ diagConjCoeff (cocharULift c) (ULift.up n)
      leibniz := fun a b => by
        classical
        change D (diagConjCoeff (cocharULift c) (ULift.up n) (a * b)) = _
        simp only [LinearMap.comp_apply, ← dynCoeff_eq_diagConjCoeff]
        change D (((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv (a * b)).coeff n) = _
        rw [map_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
        have hcounit : ∀ (m : ℤ) (x : A),
            Coalgebra.counit (R := k) (dynCoeff k c m x) =
              if m = 0 then Coalgebra.counit (R := k) x else 0 := fun m x => by
          rw [dynCoeff_eq_diagConjCoeff, counit_diagConjCoeff]
          have hiff : (ULift.up.{u} m = (0 : ULift.{u} ℤ)) ↔ (m = 0) :=
            ⟨fun h => congrArg ULift.down h, fun h => by rw [h]; rfl⟩
          simp [hiff]
        have hterm : ∀ m₁ : ℤ,
            D (dynCoeff k c m₁ a * dynCoeff k c (-m₁ + n) b) =
              (if m₁ = 0 then Coalgebra.counit (R := k) a * D (dynCoeff k c n b) else 0) +
              (if m₁ = n then D (dynCoeff k c n a) * Coalgebra.counit (R := k) b else 0) := by
          intro m₁
          rw [D.apply_mul, hcounit, hcounit]
          have hneg : (-m₁ + n = 0) ↔ (m₁ = n) := by omega
          congr 1
          · split_ifs with h0
            · subst h0; simp
            · simp
          · by_cases h2 : m₁ = n
            · subst h2; simp
            · simp [h2, hneg]
        let orb_a := (orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a
        let S := insert (0 : ℤ) (insert n orb_a.coeff.support)
        have hsub : orb_a.coeff.support ⊆ S := fun x hx =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        rw [Finset.sum_subset hsub (fun x _ hnot => by
          change D (orb_a.coeff x * _) = 0
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul, map_zero])]
        have hrew : ∀ m₁ ∈ S,
            D (orb_a.coeff m₁ * ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv b).coeff (-m₁ + n)) =
              (if m₁ = 0 then Coalgebra.counit (R := k) a * D (dynCoeff k c n b) else 0) +
              (if m₁ = n then D (dynCoeff k c n a) * Coalgebra.counit (R := k) b else 0) :=
          fun m₁ _ => hterm m₁
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single 0 (fun x _ hx => ite_eq_right (fun h => absurd h hx))
            (fun hnot => absurd (Finset.mem_insert_self 0 _) hnot)]
          simp only [↓reduceIte]; rfl
        · rw [Finset.sum_eq_single n (fun x _ hx => ite_eq_right (fun h => absurd h hx))
            (fun hnot => absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self n _)) hnot)]
          simp only [↓reduceIte]; rfl }
  map_add' D₁ D₂ := by
    ext a
    change (D₁ + D₂) (diagConjCoeff (cocharULift c) (ULift.up n) a) =
      D₁ (diagConjCoeff (cocharULift c) (ULift.up n) a) +
        D₂ (diagConjCoeff (cocharULift c) (ULift.up n) a)
    rfl
  map_smul' r D := by
    ext a
    change (r • D) (diagConjCoeff (cocharULift c) (ULift.up n) a) =
      r * D (diagConjCoeff (cocharULift c) (ULift.up n) a)
    rfl

lemma pdWeightProj_apply (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ)
    (D : PointDerivation k A) (a : A) :
    pdWeightProj c n D a = D (dynCoeff k c n a) := by
  change D (diagConjCoeff (cocharULift c) (ULift.up n) a) = D (dynCoeff k c n a)
  rw [dynCoeff_eq_diagConjCoeff]

lemma pdWeightProj_comp (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (m n : ℤ)
    (D : PointDerivation k A) :
    pdWeightProj c m (pdWeightProj c n D) = if m = n then pdWeightProj c n D else 0 := by
  ext a
  rw [pdWeightProj_apply, pdWeightProj_apply, dynCoeff_comp]
  split_ifs with h
  · subst h; rw [pdWeightProj_apply]
  · simp

lemma exists_finset_pdWeightProj_eq_zero [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ S : Finset ℤ, ∀ (D : PointDerivation k A) (n : ℤ), n ∉ S → pdWeightProj c n D = 0 := by
  classical
  obtain ⟨T, hT⟩ := ‹Algebra.FiniteType k A›.out
  refine ⟨T.biUnion fun a => ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support, ?_⟩
  intro D n hn
  have hzero : ∀ a ∈ Algebra.adjoin k (T : Set A), pdWeightProj c n D a = 0 := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      have hx_not : n ∉ ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv x).coeff.support :=
        fun h => hn (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
      rw [pdWeightProj_apply]
      change D (((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv x).coeff n) = 0
      rw [Finsupp.notMem_support_iff.mp hx_not, map_zero]
    · intro r
      rw [Algebra.algebraMap_eq_smul_one, map_smul, (pdWeightProj c n D).apply_one, smul_zero]
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro x y _ _ hx hy; rw [(pdWeightProj c n D).apply_mul, hx, hy, mul_zero, zero_mul, add_zero]
  ext a
  exact hzero a (hT.symm ▸ Algebra.mem_top)

lemma pdWeightProj_sum (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {S : Finset ℤ} (hS : ∀ (D : PointDerivation k A) (n : ℤ), n ∉ S → pdWeightProj c n D = 0)
    (D : PointDerivation k A) :
    ∑ n ∈ S, pdWeightProj c n D = D := by
  classical
  ext a
  have hsum_apply : ∀ (T : Finset ℤ) (f : ℤ → PointDerivation k A),
      (∑ n ∈ T, f n) a = ∑ n ∈ T, f n a := by
    intro T f
    induction T using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (f x a + ·) ih
  rw [hsum_apply]
  let supp := ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support
  have h1 : ∑ n ∈ S, pdWeightProj c n D a = ∑ n ∈ S ∪ supp, pdWeightProj c n D a := by
    refine Finset.sum_subset Finset.subset_union_left fun n _ hnot => ?_
    rw [hS D n hnot]; rfl
  have h2 : ∑ n ∈ supp, pdWeightProj c n D a = ∑ n ∈ S ∪ supp, pdWeightProj c n D a := by
    refine Finset.sum_subset Finset.subset_union_right fun n _ hnot => ?_
    rw [pdWeightProj_apply]
    change D (((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff n) = 0
    rw [Finsupp.notMem_support_iff.mp hnot, map_zero]
  rw [h1, ← h2]
  simp_rw [pdWeightProj_apply]
  rw [← map_sum, dynCoeff_sum]

lemma mem_pointDerivationKill_dynamicLevi_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (D : PointDerivation k A) :
    D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) ↔
      ∀ n : ℤ, n ≠ 0 → pdWeightProj c n D = 0 := by
  constructor
  · intro hD n hn
    ext a
    rw [pdWeightProj_apply]
    exact hD _ (Ideal.subset_span ⟨a, n, hn, rfl⟩)
  · intro h x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, n, hn, rfl⟩
      rw [← pdWeightProj_apply, h n hn]; rfl
    · exact map_zero D
    · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro r y hy_mem hy
      change D (r * y) = 0
      rw [D.apply_mul, hy, mul_zero, zero_add]
      have hy0 : Coalgebra.counit (R := k) y = 0 :=
        (killsIdeal_levi_iff (T := k) (1 : WithConv (A →ₐ[k] k))).mpr (one_mem _) y hy_mem
      rw [hy0, mul_zero]

lemma mem_pointDerivationKill_dynamicParabolic_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (D : PointDerivation k A) :
    D ∈ pointDerivationKill (k := k) (dynamicParabolicIdeal k A c) ↔
      ∀ n : ℤ, n < 0 → pdWeightProj c n D = 0 := by
  constructor
  · intro hD n hn
    ext a
    rw [pdWeightProj_apply]
    exact hD _ (Ideal.subset_span ⟨a, n, hn, rfl⟩)
  · intro h x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, n, hn, rfl⟩
      rw [← pdWeightProj_apply, h n hn]; rfl
    · exact map_zero D
    · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro r y hy_mem hy
      change D (r * y) = 0
      rw [D.apply_mul, hy, mul_zero, zero_add]
      have hy0 : Coalgebra.counit (R := k) y = 0 :=
        (killsIdeal_parabolic_iff (T := k) (1 : WithConv (A →ₐ[k] k))).mpr (one_mem _) y hy_mem
      rw [hy0, mul_zero]

lemma mem_pointDerivationKill_dynamicUnipotent_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (D : PointDerivation k A) :
    D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ↔
      ∀ n : ℤ, n ≤ 0 → pdWeightProj c n D = 0 := by
  constructor
  · intro hD n hn
    ext a
    rw [pdWeightProj_apply]
    rcases lt_or_eq_of_le hn with hlt | rfl
    · exact hD _ (Ideal.subset_span (Or.inl ⟨a, n, hlt, rfl⟩))
    · have h0 := hD _ (Ideal.subset_span (Or.inr ⟨a, rfl⟩))
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, D.apply_one, smul_zero, sub_zero] at h0
      exact h0
  · intro h x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩)
      · rw [← pdWeightProj_apply, h n (le_of_lt hn)]; rfl
      · rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, D.apply_one, smul_zero, sub_zero,
          ← pdWeightProj_apply, h 0 le_rfl]; rfl
    · exact map_zero D
    · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro r y hy_mem hy
      change D (r * y) = 0
      rw [D.apply_mul, hy, mul_zero, zero_add]
      have hy0 : Coalgebra.counit (R := k) y = 0 :=
        (killsIdeal_unipotent_iff (T := k) (1 : WithConv (A →ₐ[k] k))).mpr (one_mem _) y hy_mem
      rw [hy0, mul_zero]

lemma mem_pointDerivationKill_dynamicUnipotent_neg_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (D : PointDerivation k A) :
    D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) ↔
      ∀ n : ℤ, 0 ≤ n → pdWeightProj c n D = 0 := by
  rw [mem_pointDerivationKill_dynamicUnipotent_iff]
  constructor
  · intro h n hn
    have h1 := h (-n) (by omega)
    ext a
    have ha := congrArg (fun F : PointDerivation k A => F a) h1
    rw [pdWeightProj_apply, dynCoeff_neg, neg_neg] at ha
    rw [pdWeightProj_apply]
    exact ha
  · intro h n hn
    have h1 := h (-n) (by omega)
    ext a
    have ha := congrArg (fun F : PointDerivation k A => F a) h1
    rw [pdWeightProj_apply] at ha ⊢
    rw [dynCoeff_neg]
    exact ha

/-- **Lie algebra triangular decomposition** `Lie(G) ≃ₗ[k] Lie(U_G(-c)) × Lie(L_G(c)) × Lie(U_G(c))`! -/
noncomputable def pointDerivation_dynamic_equiv [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    PointDerivation k A ≃ₗ[k]
      PointDerivation k (A ⧸ dynamicUnipotentIdeal k A c.neg) ×
      PointDerivation k (A ⧸ dynamicLeviIdeal k A c) ×
      PointDerivation k (A ⧸ dynamicUnipotentIdeal k A c) := by
  classical
  let S := (exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c).choose
  have hS : ∀ (D : PointDerivation k A) (n : ℤ), n ∉ S → pdWeightProj c n D = 0 :=
    (exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c).choose_spec
  let πNeg : PointDerivation k A →ₗ[k] PointDerivation k A :=
    ∑ n ∈ S.filter (· < 0), pdWeightProj c n
  let πZero : PointDerivation k A →ₗ[k] PointDerivation k A := pdWeightProj c 0
  let πPos : PointDerivation k A →ₗ[k] PointDerivation k A :=
    ∑ n ∈ S.filter (0 < ·), pdWeightProj c n
  have hproj_sum_apply : ∀ (T : Finset ℤ) (D : PointDerivation k A) (m : ℤ),
      pdWeightProj c m (∑ n ∈ T, pdWeightProj c n D) = if m ∈ T then pdWeightProj c m D else 0 := by
    intro T D m
    rw [map_sum]
    simp_rw [pdWeightProj_comp]
    by_cases hm : m ∈ T
    · rw [Finset.sum_eq_single m (fun n _ hnm => ite_eq_right (fun h => absurd h (Ne.symm hnm)))
        (fun h => absurd hm h)]
      simp [hm]
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun n hn => ite_eq_right (fun (h : m = n) => hm (h ▸ hn))
  have hNeg_mem : ∀ D, πNeg D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) := fun D => by
    rw [mem_pointDerivationKill_dynamicUnipotent_neg_iff]
    intro m hm
    dsimp only [πNeg]; rw [LinearMap.sum_apply, hproj_sum_apply]
    exact ite_eq_right fun hmem => absurd (Finset.mem_filter.mp hmem).2 (by omega)
  have hZero_mem : ∀ D, πZero D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := fun D => by
    rw [mem_pointDerivationKill_dynamicLevi_iff]
    intro m hm
    dsimp only [πZero]; rw [pdWeightProj_comp]
    exact ite_eq_right (fun h => absurd h hm)
  have hPos_mem : ∀ D, πPos D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) := fun D => by
    rw [mem_pointDerivationKill_dynamicUnipotent_iff]
    intro m hm
    dsimp only [πPos]; rw [LinearMap.sum_apply, hproj_sum_apply]
    exact ite_eq_right fun hmem => absurd (Finset.mem_filter.mp hmem).2 (by omega)
  have hsum_id : ∀ D : PointDerivation k A, πNeg D + πZero D + πPos D = D := fun D => by
    dsimp only [πNeg, πZero, πPos]
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    have hsplit : ∑ n ∈ S, pdWeightProj c n D =
        (∑ n ∈ S.filter (· < 0), pdWeightProj c n D) +
        (∑ n ∈ S.filter (· = 0), pdWeightProj c n D) +
        (∑ n ∈ S.filter (0 < ·), pdWeightProj c n D) := by
      have h1 := Finset.sum_filter_add_sum_filter_not S (· < 0) (fun n => pdWeightProj c n D)
      have h2 := Finset.sum_filter_add_sum_filter_not (S.filter (fun n => ¬ n < 0)) (· = 0)
        (fun n => pdWeightProj c n D)
      have hf1 : (S.filter (fun n => ¬ n < 0)).filter (· = 0) = S.filter (· = 0) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, h2⟩⟩
      have hf2 : (S.filter (fun n => ¬ n < 0)).filter (fun n => ¬ n = 0) = S.filter (0 < ·) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, by omega⟩⟩
      rw [hf1, hf2] at h2
      rw [← h1, ← h2, add_assoc]
    have h0term : ∑ n ∈ S.filter (· = 0), pdWeightProj c n D = pdWeightProj c 0 D := by
      by_cases h0 : (0 : ℤ) ∈ S
      · rw [Finset.sum_eq_single (0 : ℤ) (fun n hn hne => absurd (Finset.mem_filter.mp hn).2 hne)
          (fun hnot => absurd (Finset.mem_filter.mpr ⟨h0, rfl⟩) (by simpa using hnot))]
      · rw [hS D 0 h0]
        exact Finset.sum_eq_zero fun n hn => by rw [(Finset.mem_filter.mp hn).2, hS D 0 h0]
    rw [← h0term, ← hsplit, pdWeightProj_sum c hS]
  let eKill : PointDerivation k A ≃ₗ[k]
      pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) ×
      pointDerivationKill (k := k) (dynamicLeviIdeal k A c) ×
      pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :=
    { toFun := fun D => (⟨πNeg D, hNeg_mem D⟩, ⟨πZero D, hZero_mem D⟩, ⟨πPos D, hPos_mem D⟩)
      invFun := fun ⟨D₁, D₂, D₃⟩ => D₁.1 + D₂.1 + D₃.1
      map_add' := fun D₁ D₂ => by
        apply Prod.ext
        · exact Subtype.ext (map_add πNeg D₁ D₂)
        · exact Prod.ext (Subtype.ext (map_add πZero D₁ D₂)) (Subtype.ext (map_add πPos D₁ D₂))
      map_smul' := fun r D => by
        apply Prod.ext
        · exact Subtype.ext (map_smul πNeg r D)
        · exact Prod.ext (Subtype.ext (map_smul πZero r D)) (Subtype.ext (map_smul πPos r D))
      left_inv := fun D => hsum_id D
      right_inv := fun ⟨D₁, D₂, D₃⟩ => by
        have h1 := (mem_pointDerivationKill_dynamicUnipotent_neg_iff c D₁.1).mp D₁.2
        have h2 := (mem_pointDerivationKill_dynamicLevi_iff c D₂.1).mp D₂.2
        have h3 := (mem_pointDerivationKill_dynamicUnipotent_iff c D₃.1).mp D₃.2
        have hD1_eq : πNeg D₁.1 = D₁.1 := by
          have h := hsum_id D₁.1
          have hz : πZero D₁.1 = 0 := h1 0 le_rfl
          have hp : πPos D₁.1 = 0 := by
            dsimp only [πPos]; rw [LinearMap.sum_apply]
            exact Finset.sum_eq_zero fun n hn => h1 n (le_of_lt (Finset.mem_filter.mp hn).2)
          rw [hz, hp, add_zero, add_zero] at h; exact h
        have hD2_eq : πZero D₂.1 = D₂.1 := by
          have h := hsum_id D₂.1
          have hn : πNeg D₂.1 = 0 := by
            dsimp only [πNeg]; rw [LinearMap.sum_apply]
            exact Finset.sum_eq_zero fun n hn => h2 n (ne_of_lt (Finset.mem_filter.mp hn).2)
          have hp : πPos D₂.1 = 0 := by
            dsimp only [πPos]; rw [LinearMap.sum_apply]
            exact Finset.sum_eq_zero fun n hn => h2 n (ne_of_gt (Finset.mem_filter.mp hn).2)
          rw [hn, hp, zero_add, add_zero] at h; exact h
        have hD3_eq : πPos D₃.1 = D₃.1 := by
          have h := hsum_id D₃.1
          have hn : πNeg D₃.1 = 0 := by
            dsimp only [πNeg]; rw [LinearMap.sum_apply]
            exact Finset.sum_eq_zero fun n hn => h3 n (le_of_lt (Finset.mem_filter.mp hn).2)
          have hz : πZero D₃.1 = 0 := h3 0 le_rfl
          rw [hn, hz, zero_add, zero_add] at h; exact h
        have hN2 : πNeg D₂.1 = 0 := by
          dsimp only [πNeg]; rw [LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun n hn => h2 n (ne_of_lt (Finset.mem_filter.mp hn).2)
        have hN3 : πNeg D₃.1 = 0 := by
          dsimp only [πNeg]; rw [LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun n hn => h3 n (le_of_lt (Finset.mem_filter.mp hn).2)
        have hZ1 : πZero D₁.1 = 0 := h1 0 le_rfl
        have hZ3 : πZero D₃.1 = 0 := h3 0 le_rfl
        have hP1 : πPos D₁.1 = 0 := by
          dsimp only [πPos]; rw [LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun n hn => h1 n (le_of_lt (Finset.mem_filter.mp hn).2)
        have hP2 : πPos D₂.1 = 0 := by
          dsimp only [πPos]; rw [LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun n hn => h2 n (ne_of_gt (Finset.mem_filter.mp hn).2)
        apply Prod.ext
        · exact Subtype.ext (by simp [map_add, hD1_eq, hN2, hN3])
        · apply Prod.ext
          · exact Subtype.ext (by simp [map_add, hZ1, hD2_eq, hZ3])
          · exact Subtype.ext (by simp [map_add, hP1, hP2, hD3_eq]) }
  let e1 := (pointDerivationQuotEquiv (k := k) (dynamicUnipotentIdeal k A c.neg)).symm
  let e2 := (pointDerivationQuotEquiv (k := k) (dynamicLeviIdeal k A c)).symm
  let e3 := (pointDerivationQuotEquiv (k := k) (dynamicUnipotentIdeal k A c)).symm
  exact eKill.trans (e1.prodCongr (e2.prodCongr e3))

/-- **Dimension sum for the open cell**: for any reduced finite-type Hopf algebra `A` over `k = k̄`,
`algDim U_G(-c) + algDim L_G(c) + algDim U_G(c) = algDim G`! -/
theorem algDim_dynamicUnipotent_neg_add_levi_add_pos [IsAlgClosed k] [Algebra.FiniteType k A]
    [_root_.IsReduced A] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    algDim (A ⧸ dynamicUnipotentIdeal k A c.neg) +
      algDim (A ⧸ dynamicLeviIdeal k A c) +
      algDim (A ⧸ dynamicUnipotentIdeal k A c) = algDim A := by
  have _ : Algebra.FiniteType k (A ⧸ dynamicUnipotentIdeal k A c.neg) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ dynamicUnipotentIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have _ : _root_.IsReduced (A ⧸ dynamicUnipotentIdeal k A c.neg) := isReduced_dynamicUnipotent c.neg
  have _ : _root_.IsReduced (A ⧸ dynamicLeviIdeal k A c) := isReduced_dynamicLevi c
  have _ : _root_.IsReduced (A ⧸ dynamicUnipotentIdeal k A c) := isReduced_dynamicUnipotent c
  have hfinG : Module.Finite k (PointDerivation k (A)) := inferInstance
  have hdimG := algDim_eq_finrank_pointDerivation (k := k) (A := A)
  have hfinUm : Module.Finite k (PointDerivation k (A ⧸ dynamicUnipotentIdeal k A c.neg)) := inferInstance
  have hdimUm := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ dynamicUnipotentIdeal k A c.neg)
  have hfinL : Module.Finite k (PointDerivation k (A ⧸ dynamicLeviIdeal k A c)) := inferInstance
  have hdimL := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ dynamicLeviIdeal k A c)
  have hfinUp : Module.Finite k (PointDerivation k (A ⧸ dynamicUnipotentIdeal k A c)) := inferInstance
  have hdimUp := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ dynamicUnipotentIdeal k A c)
  have heq := (pointDerivation_dynamic_equiv (k := k) c).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod] at heq
  omega

end LieWeightDecomposition

/-! ### Section 5: The Open Cell and Connectedness of `L_G(c)` and `P_G(c)` -/

section OpenCellAndConnectedness

open scoped MonObj

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Direct algebraic proof that `U_G(-c)(k) ∩ P_G(c)(k) = {1}`! -/
lemma eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {g : WithConv (A →ₐ[k] k)}
    (hu : g ∈ uniSubgroup k k c.neg) (hp : g ∈ parSubgroup k k c) : g = 1 := by
  obtain ⟨hu_neg, hu_zero⟩ := (mem_uniSubgroup_iff k k c.neg g).mp hu
  have hp_neg := (mem_parSubgroup_iff k k c g).mp hp
  apply WithConv.ext; apply AlgHom.ext; intro a
  change g.ofConv a = Coalgebra.counit (R := k) a
  conv_lhs => rw [← dynCoeff_sum c a]
  rw [map_sum]
  let supp := ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support
  have hzero_ne : ∀ n : ℤ, n ≠ 0 → g.ofConv (dynCoeff k c n a) = 0 := fun n hn => by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hp_neg a n hlt
    · have := hu_neg a (-n) (by omega)
      rwa [dynCoeff_neg, neg_neg] at this
  have hzero_0 : g.ofConv (dynCoeff k c 0 a) = Coalgebra.counit (R := k) a := by
    have := hu_zero a
    rw [dynCoeff_neg, neg_zero] at this
    exact this
  by_cases h0 : (0 : ℤ) ∈ supp
  · rw [Finset.sum_eq_single 0 (fun n _ hn => hzero_ne n hn) (fun h => absurd h0 h)]
    exact hzero_0
  · have hsum0 : ∑ n ∈ supp, g.ofConv (dynCoeff k c n a) = 0 :=
      Finset.sum_eq_zero fun n hn => hzero_ne n (fun h => h0 (h ▸ hn))
    have hc0 : dynCoeff k c 0 a = 0 := Finsupp.notMem_support_iff.mp h0
    rw [hc0, map_zero] at hzero_0
    rw [hsum0, hzero_0]

/-- Direct algebraic proof that `L_G(c)(k) ∩ U_G(c)(k) = {1}`! -/
lemma eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {g : WithConv (A →ₐ[k] k)}
    (hl : g ∈ leviSubgroup k k c) (hu : g ∈ uniSubgroup k k c) : g = 1 := by
  have hl_ne := (mem_leviSubgroup_iff k k c g).mp hl
  obtain ⟨_, hu_zero⟩ := (mem_uniSubgroup_iff k k c g).mp hu
  apply WithConv.ext; apply AlgHom.ext; intro a
  change g.ofConv a = Coalgebra.counit (R := k) a
  conv_lhs => rw [← dynCoeff_sum c a]
  rw [map_sum]
  let supp := ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support
  by_cases h0 : (0 : ℤ) ∈ supp
  · rw [Finset.sum_eq_single 0 (fun n _ hn => hl_ne a n hn) (fun h => absurd h0 h)]
    exact hu_zero a
  · have hsum0 : ∑ n ∈ supp, g.ofConv (dynCoeff k c n a) = 0 :=
      Finset.sum_eq_zero fun n hn => hl_ne a n (fun h => h0 (h ▸ hn))
    have hc0 : dynCoeff k c 0 a = 0 := Finsupp.notMem_support_iff.mp h0
    have hε := hu_zero a
    rw [hc0, map_zero] at hε
    rw [hsum0]
    simpa using hε

/-- `L_G(c)(k)` normalizes `U_G(-c)(k)`! -/
lemma mem_uniSubgroup_neg_conj_of_mem_leviSubgroup
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {l u : WithConv (A →ₐ[k] k)}
    (hl : l ∈ leviSubgroup k k c) (hu : u ∈ uniSubgroup k k c.neg) :
    l * u * l⁻¹ ∈ uniSubgroup k k c.neg := by
  have hl_neg : l ∈ leviSubgroup k k c.neg := by
    rw [mem_leviSubgroup_iff] at hl ⊢
    intro a n hn
    rw [dynCoeff_neg]
    exact hl a (-n) (neg_ne_zero.mpr hn)
  obtain ⟨ψ, hψ_zero, hψ_poly⟩ := hu
  let Ck : k →ₐ[k] Polynomial k := Polynomial.CAlgHom (R := k) (A := k)
  let ψ' : WithConv (A →ₐ[k] Polynomial k) := convPost k A Ck l * ψ * (convPost k A Ck l)⁻¹
  refine ⟨ψ', ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker] at hψ_zero ⊢
    dsimp only [ψ']
    rw [map_mul, map_mul, map_inv, hψ_zero, mul_one, mul_inv_cancel]
  · dsimp only [ψ']
    have hC_poly : convPost k A (polyT k k) (convPost k A Ck l) = convPost k A (laurentConst k k) l := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      change polyToLaurent k (Polynomial.C (l.ofConv a)) = algebraMap k (GmHopf k) (l.ofConv a)
      exact Polynomial.aeval_C _ _
    rw [map_mul, map_mul, map_inv, hC_poly, hψ_poly, map_mul, map_mul, map_inv,
      hl_neg]

/-- Abstract open-cell dominance lemma for a triple product `Spec B₁ × Spec B₂ × Spec B₃ → Spec A`
(avoids typeclass unfolding on nested quotients): if the multiplication map is injective on
`k`-points and `algDim B₁ + algDim B₂ + algDim B₃ = algDim A`, its image contains a nonempty
basic open `D(f)` of `G(k)`! -/
private lemma exists_basicOpen_of_triple_mul [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    {B₁ B₂ B₃ : Type u}
    [CommRing B₁] [IsDomain B₁] [Algebra k B₁] [Algebra.FiniteType k B₁]
    [CommRing B₂] [IsDomain B₂] [Algebra k B₂] [Algebra.FiniteType k B₂]
    [CommRing B₃] [IsDomain B₃] [Algebra k B₃] [Algebra.FiniteType k B₃]
    (π₁ : A →ₐ[k] B₁) (π₂ : A →ₐ[k] B₂) (π₃ : A →ₐ[k] B₃)
    (hdim : algDim B₁ + algDim B₂ + algDim B₃ = algDim A)
    (hinj : ∀ (x₁ y₁ : B₁ →ₐ[k] k) (x₂ y₂ : B₂ →ₐ[k] k) (x₃ y₃ : B₃ →ₐ[k] k),
      WithConv.toConv (x₁.comp π₁) * WithConv.toConv (x₂.comp π₂) * WithConv.toConv (x₃.comp π₃) =
        WithConv.toConv (y₁.comp π₁) * WithConv.toConv (y₂.comp π₂) * WithConv.toConv (y₃.comp π₃) →
      x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃) :
    ∃ f : A, f ≠ 0 ∧ ∀ g : WithConv (A →ₐ[k] k), g.ofConv f ≠ 0 →
      ∃ (x₁ : B₁ →ₐ[k] k) (x₂ : B₂ →ₐ[k] k) (x₃ : B₃ →ₐ[k] k),
        g = WithConv.toConv (x₁.comp π₁) * WithConv.toConv (x₂.comp π₂) * WithConv.toConv (x₃.comp π₃) := by
  let C12 := B₁ ⊗[k] B₂
  let C := C12 ⊗[k] B₃
  have _ : Algebra.FiniteType k C12 := algebraFiniteType_tensorProduct (k := k)
  have _ : Algebra.FiniteType k C := algebraFiniteType_tensorProduct (k := k)
  have _ : IsDomain C12 := isDomain_tensorProduct_of_isAlgClosed
  have _ : IsDomain C := isDomain_tensorProduct_of_isAlgClosed
  have hdimC : algDim C = algDim A := by
    rw [algDim_tensorProduct (k := k), algDim_tensorProduct (k := k), hdim]
  let ι₁ : B₁ →ₐ[k] C :=
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := C12) (B := B₃)).comp
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := B₁) (B := B₂))
  let ι₂ : B₂ →ₐ[k] C :=
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := C12) (B := B₃)).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := B₁) (B := B₂))
  let ι₃ : B₃ →ₐ[k] C :=
    Algebra.TensorProduct.includeRight (R := k) (A := C12) (B := B₃)
  let g₁ : WithConv (A →ₐ[k] C) := WithConv.toConv (ι₁.comp π₁)
  let g₂ : WithConv (A →ₐ[k] C) := WithConv.toConv (ι₂.comp π₂)
  let g₃ : WithConv (A →ₐ[k] C) := WithConv.toConv (ι₃.comp π₃)
  let μCell : A →ₐ[k] C := (g₁ * g₂ * g₃).ofConv
  have hμ_eval : ∀ x : C →ₐ[k] k,
      WithConv.toConv (x.comp μCell) =
        WithConv.toConv ((x.comp ι₁).comp π₁) *
          WithConv.toConv ((x.comp ι₂).comp π₂) *
          WithConv.toConv ((x.comp ι₃).comp π₃) := fun x => by
    have h1 : WithConv.toConv (x.comp μCell) = convPost k A x (g₁ * g₂ * g₃) := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      exact (convPost_ofConv_apply k x (g₁ * g₂ * g₃) a).symm
    rw [h1, map_mul, map_mul]
    congr 1
    · congr 1
      · apply WithConv.ext; apply AlgHom.ext; intro a; exact convPost_ofConv_apply k x g₁ a
      · apply WithConv.ext; apply AlgHom.ext; intro a; exact convPost_ofConv_apply k x g₂ a
    · apply WithConv.ext; apply AlgHom.ext; intro a; exact convPost_ofConv_apply k x g₃ a
  have hμ_pt_inj : Function.Injective (fun x : C →ₐ[k] k => x.comp μCell) := by
    intro x y hxy
    have hprod : WithConv.toConv (x.comp μCell) = WithConv.toConv (y.comp μCell) :=
      congrArg WithConv.toConv hxy
    rw [hμ_eval x, hμ_eval y] at hprod
    obtain ⟨hx1, hx2, hx3⟩ := hinj (x.comp ι₁) (y.comp ι₁) (x.comp ι₂) (y.comp ι₂)
      (x.comp ι₃) (y.comp ι₃) hprod
    apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext
      · exact hx1
      · exact hx2
    · exact hx3
  have hμ_inj : Function.Injective μCell := by
    let K : Ideal A := RingHom.ker μCell.toRingHom
    have _ : K.IsPrime := RingHom.ker_isPrime μCell.toRingHom
    have _ : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
    have _ : Algebra.FiniteType k (A ⧸ K) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
    let μBar : (A ⧸ K) →ₐ[k] C := Ideal.Quotient.liftₐ K μCell (fun _ hx => hx)
    have hμBar_inj : Function.Injective μBar := by
      intro a b hab
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]
      change μCell (a - b) = 0
      rw [map_sub, sub_eq_zero]
      exact hab
    obtain ⟨s, hs_ne, hfib⟩ := fiber_dimension_generic μBar hμBar_inj
    obtain ⟨y, hys_ne⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A ⧸ K) hs_ne
    obtain ⟨hIy_ne, hdim_eq⟩ := hfib y hys_ne
    let Iy : Ideal C := Ideal.map μBar.toRingHom (RingHom.ker y.toRingHom)
    have hIy_rad_ne : Iy.radical ≠ ⊤ := fun htop =>
      hIy_ne ((Ideal.radical_eq_top (I := Iy)).mp htop)
    have _ : Nontrivial (C ⧸ Iy.radical) := Ideal.Quotient.nontrivial_iff.mpr hIy_rad_ne
    have _ : Algebra.FiniteType k (C ⧸ Iy.radical) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iy.radical) Ideal.Quotient.mk_surjective
    have _ : _root_.IsReduced (C ⧸ Iy.radical) := ⟨fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨n, hn⟩ := hx
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical Iy ⟨n, hn⟩)⟩
    have hsub_fib : Subsingleton ((C ⧸ Iy.radical) →ₐ[k] k) := by
      constructor; intro f₁ f₂
      have hcomp_eq : ∀ f : (C ⧸ Iy.radical) →ₐ[k] k,
          (f.comp (Ideal.Quotient.mkₐ k Iy.radical)).comp μCell = y.comp (Ideal.Quotient.mkₐ k K) := fun f => by
        apply AlgHom.ext; intro a
        let b : A ⧸ K := Ideal.Quotient.mk K a
        have hsub : b - algebraMap k (A ⧸ K) (y b) ∈ RingHom.ker y.toRingHom := by
          simp [RingHom.mem_ker]
        have hmem : μBar (b - algebraMap k (A ⧸ K) (y b)) ∈ Iy.radical :=
          Ideal.le_radical (Ideal.mem_map_of_mem μBar.toRingHom hsub)
        have h0 : f (Ideal.Quotient.mk Iy.radical (μBar (b - algebraMap k (A ⧸ K) (y b)))) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
        rw [map_sub, AlgHom.commutes, map_sub, map_sub] at h0
        change f (Ideal.Quotient.mk Iy.radical (μBar b)) - f (algebraMap k (C ⧸ Iy.radical) (y b)) = 0 at h0
        rw [AlgHom.commutes, sub_eq_zero] at h0
        exact h0
      have heq := hμ_pt_inj ((hcomp_eq f₁).trans (hcomp_eq f₂).symm)
      apply Ideal.Quotient.algHom_ext
      exact heq
    have hdim_fib : algDim (C ⧸ Iy) = 0 := by
      rw [← algDim_quotient_radical Iy]
      exact (algDim_eq_zero_iff_finite_algHom (k := k) (A := C ⧸ Iy.radical)).mpr
        (@Finite.of_subsingleton _ hsub_fib)
    have hdim_AK : algDim (A ⧸ K) = algDim A := by
      rw [hdim_fib, add_zero] at hdim_eq
      rw [← hdim_eq, hdimC]
    have hK_bot : K = ⊥ := eq_bot_of_algDim_quotient_eq (k := k) (I := K)
      (Ideal.IsPrime.ne_top ‹K.IsPrime›) hdim_AK
    exact (RingHom.injective_iff_ker_eq_bot μCell.toRingHom).mpr hK_bot
  obtain ⟨f, hf_ne, hopen⟩ := exists_basicOpen_subset_range_algHom μCell hμ_inj
  refine ⟨f, hf_ne, fun g hgf => ?_⟩
  obtain ⟨x, hx⟩ := hopen g.ofConv hgf
  refine ⟨x.comp ι₁, x.comp ι₂, x.comp ι₃, ?_⟩
  have h := congrArg WithConv.toConv hx
  rw [hμ_eval x] at h
  exact h.symm

/-- **Connectedness of `L_G(c)`**: for any connected reduced finite-type Hopf algebra `A`
(`IsDomain A`) over `k = k̄` and any cocharacter `c : 𝔾_m → G`, `L_G(c) = Spec (A ⧸ dynamicLeviIdeal k A c)`
is connected (`IsDomain (A ⧸ dynamicLeviIdeal k A c)`)! -/
theorem isDomain_dynamicLevi [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsDomain (A ⧸ dynamicLeviIdeal k A c) := by
  let IUm := dynamicUnipotentIdeal k A c.neg
  let IL := dynamicLeviIdeal k A c
  let IUp := dynamicUnipotentIdeal k A c
  let AUm := A ⧸ IUm
  let AL := A ⧸ IL
  let AUp := A ⧸ IUp
  have _ : Algebra.FiniteType k AUm :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IUm) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k AL :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IL) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k AUp :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IUp) Ideal.Quotient.mk_surjective
  have _ : IsDomain AUm := isDomain_dynamicUnipotent c.neg
  have _ : _root_.IsReduced AL := isReduced_dynamicLevi c
  have _ : IsDomain AUp := isDomain_dynamicUnipotent c
  let pL := identityComponentIdeal k AL
  let AL0 := AL ⧸ pL
  have _ : Algebra.FiniteType k AL0 :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k pL) Ideal.Quotient.mk_surjective
  have _ : IsDomain AL0 := isDomain_quotient_identityComponentIdeal k AL
  let πUm : A →ₐ[k] AUm := Ideal.Quotient.mkₐ k IUm
  let πL : A →ₐ[k] AL := Ideal.Quotient.mkₐ k IL
  let πL0 : A →ₐ[k] AL0 := (Ideal.Quotient.mkₐ k pL).comp πL
  let πUp : A →ₐ[k] AUp := Ideal.Quotient.mkₐ k IUp
  -- Uniqueness of decomposition `u⁻ * l * u⁺` for `u⁻ ∈ U_G(-c)(k)`, `l ∈ L_G(c)(k)`, `u⁺ ∈ U_G(c)(k)`!
  have huniq_decomp : ∀ {u₁m u₂m l₁ l₂ u₁p u₂p : WithConv (A →ₐ[k] k)},
      u₁m ∈ uniSubgroup k k c.neg → u₂m ∈ uniSubgroup k k c.neg →
      l₁ ∈ leviSubgroup k k c → l₂ ∈ leviSubgroup k k c →
      u₁p ∈ uniSubgroup k k c → u₂p ∈ uniSubgroup k k c →
      u₁m * l₁ * u₁p = u₂m * l₂ * u₂p →
      u₁m = u₂m ∧ l₁ = l₂ ∧ u₁p = u₂p := by
    intro u₁m u₂m l₁ l₂ u₁p u₂p hu₁m hu₂m hl₁ hl₂ hu₁p hu₂p heq
    have hdiff : u₂m⁻¹ * u₁m = (l₂ * u₂p) * (l₁ * u₁p)⁻¹ := by
      have := congrArg (fun z => u₂m⁻¹ * z * (l₁ * u₁p)⁻¹) heq
      simpa [mul_assoc] using this
    have hL_uni : u₂m⁻¹ * u₁m ∈ uniSubgroup k k c.neg := mul_mem (inv_mem hu₂m) hu₁m
    have hR_par : (l₂ * u₂p) * (l₁ * u₁p)⁻¹ ∈ parSubgroup k k c := by
      have hl1p : l₁ ∈ parSubgroup k k c := (killsIdeal_parabolic_iff k l₁).mp fun x hx =>
        (killsIdeal_levi_iff k l₁).mpr hl₁ x (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c hx)
      have hl2p : l₂ ∈ parSubgroup k k c := (killsIdeal_parabolic_iff k l₂).mp fun x hx =>
        (killsIdeal_levi_iff k l₂).mpr hl₂ x (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c hx)
      have hu1p' : u₁p ∈ parSubgroup k k c := (killsIdeal_parabolic_iff k u₁p).mp fun x hx =>
        (killsIdeal_unipotent_iff k u₁p).mpr hu₁p x (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c hx)
      have hu2p' : u₂p ∈ parSubgroup k k c := (killsIdeal_parabolic_iff k u₂p).mp fun x hx =>
        (killsIdeal_unipotent_iff k u₂p).mpr hu₂p x (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c hx)
      exact mul_mem (mul_mem hl2p hu2p') (inv_mem (mul_mem hl1p hu1p'))
    have h1 : u₂m⁻¹ * u₁m = 1 :=
      eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup c hL_uni (hdiff ▸ hR_par)
    have hum : u₁m = u₂m := (inv_mul_eq_one.mp h1).symm
    subst hum
    have hlu : l₁ * u₁p = l₂ * u₂p := by
      have := congrArg (u₁m⁻¹ * ·) heq
      simpa [mul_assoc] using this
    have hldiff : l₂⁻¹ * l₁ = u₂p * u₁p⁻¹ := by
      have := congrArg (fun z => l₂⁻¹ * z * u₁p⁻¹) hlu
      simpa [mul_assoc] using this
    have hl12 : l₂⁻¹ * l₁ = 1 :=
      eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c (mul_mem (inv_mem hl₂) hl₁)
        (hldiff ▸ mul_mem hu₂p (inv_mem hu₁p))
    have hl_eq : l₁ = l₂ := (inv_mul_eq_one.mp hl12).symm
    subst hl_eq
    have hu_eq : u₁p = u₂p := mul_left_cancel hlu
    exact ⟨rfl, rfl, hu_eq⟩
  -- Apply the open-cell dominance lemma!
  have hdim_sum : algDim AUm + algDim AL0 + algDim AUp = algDim A := by
    rw [algDim_quotient_identityComponentIdeal (k := k) (A := AL)]
    exact algDim_dynamicUnipotent_neg_add_levi_add_pos c
  obtain ⟨f, hf_ne, hopen⟩ := exists_basicOpen_of_triple_mul πUm πL0 πUp hdim_sum (by
    intro x₁ y₁ x₂ y₂ x₃ y₃ hprod
    have hmem_um : ∀ z : AUm →ₐ[k] k, WithConv.toConv (z.comp πUm) ∈ uniSubgroup k k c.neg := fun z =>
      (killsIdeal_unipotent_iff k _).mp fun a ha => by
        change z (Ideal.Quotient.mk IUm a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hmem_l : ∀ z : AL0 →ₐ[k] k, WithConv.toConv (z.comp πL0) ∈ leviSubgroup k k c := fun z =>
      (killsIdeal_levi_iff k _).mp fun a ha => by
        change z (Ideal.Quotient.mk pL (Ideal.Quotient.mk IL a)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
    have hmem_up : ∀ z : AUp →ₐ[k] k, WithConv.toConv (z.comp πUp) ∈ uniSubgroup k k c := fun z =>
      (killsIdeal_unipotent_iff k _).mp fun a ha => by
        change z (Ideal.Quotient.mk IUp a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    obtain ⟨h1, h2, h3⟩ := huniq_decomp (hmem_um x₁) (hmem_um y₁) (hmem_l x₂) (hmem_l y₂)
      (hmem_up x₃) (hmem_up y₃) hprod
    refine ⟨?_, ?_, ?_⟩
    · apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
    · apply Ideal.Quotient.algHom_ext; apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h2) a
    · apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h3) a)
  -- Step 4: Every `k`-point `lB` of `AL = A / IL` kills `pL = identityComponentIdeal k AL`!
  apply isDomain_of_forall_kPoint_kills_identityComponent (k := k) (A := AL)
  intro lB
  let l : WithConv (A →ₐ[k] k) := WithConv.toConv (lB.ofConv.comp πL)
  have hl_levi : l ∈ leviSubgroup k k c := (killsIdeal_levi_iff k l).mp fun a ha => by
    change lB.ofConv (Ideal.Quotient.mk IL a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let f' : A := leftTransAlgHom l⁻¹ f
  have hf'_ne : f' ≠ 0 := fun h0 => hf_ne ((leftTransAlgEquiv l⁻¹).injective (h0.trans (map_zero _).symm))
  have hff'_ne : f * f' ≠ 0 := mul_ne_zero hf_ne hf'_ne
  obtain ⟨g0, hg0_ne⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hff'_ne
  let g : WithConv (A →ₐ[k] k) := WithConv.toConv g0
  have hgf_ne : g.ofConv f ≠ 0 := fun h => hg0_ne (by rw [map_mul, h, zero_mul])
  have hlgf_ne : (l⁻¹ * g).ofConv f ≠ 0 := by
    have htr := AlgHom.congr_fun (comp_leftTransAlgHom g l⁻¹) f
    change g.ofConv f' = (l⁻¹ * g).ofConv f at htr
    rw [← htr]
    exact fun h => hg0_ne (by rw [map_mul, h, mul_zero])
  obtain ⟨x₁₁, x₁₂, x₁₃, hg_eq1⟩ := hopen g hgf_ne
  obtain ⟨x₂₁, x₂₂, x₂₃, hg_eq2⟩ := hopen (l⁻¹ * g) hlgf_ne
  let u₁m : WithConv (A →ₐ[k] k) := WithConv.toConv (x₁₁.comp πUm)
  let l₁B0 : WithConv (AL0 →ₐ[k] k) := WithConv.toConv x₁₂
  let l₁B : WithConv (AL →ₐ[k] k) := WithConv.toConv (l₁B0.ofConv.comp (Ideal.Quotient.mkₐ k pL))
  let l₁ : WithConv (A →ₐ[k] k) := WithConv.toConv (l₁B.ofConv.comp πL)
  let u₁p : WithConv (A →ₐ[k] k) := WithConv.toConv (x₁₃.comp πUp)
  let u₂m : WithConv (A →ₐ[k] k) := WithConv.toConv (x₂₁.comp πUm)
  let l₂B0 : WithConv (AL0 →ₐ[k] k) := WithConv.toConv x₂₂
  let l₂B : WithConv (AL →ₐ[k] k) := WithConv.toConv (l₂B0.ofConv.comp (Ideal.Quotient.mkₐ k pL))
  let l₂ : WithConv (A →ₐ[k] k) := WithConv.toConv (l₂B.ofConv.comp πL)
  let u₂p : WithConv (A →ₐ[k] k) := WithConv.toConv (x₂₃.comp πUp)
  have hl1_eq : l₁ = WithConv.toConv (x₁₂.comp πL0) := by
    apply WithConv.ext; apply AlgHom.ext; intro a; rfl
  have hl2_eq : l₂ = WithConv.toConv (x₂₂.comp πL0) := by
    apply WithConv.ext; apply AlgHom.ext; intro a; rfl
  have hg_eq1' : g = u₁m * l₁ * u₁p := by
    rw [hg_eq1, hl1_eq]
  have hg_eq2' : g = (l * u₂m * l⁻¹) * (l * l₂) * u₂p := by
    have h := congrArg (l * ·) hg_eq2
    simp only [mul_inv_cancel_left] at h
    rw [← hl2_eq] at h
    change g = l * (u₂m * l₂ * u₂p) at h
    rw [h]; group
  have hu₁m_mem : u₁m ∈ uniSubgroup k k c.neg := (killsIdeal_unipotent_iff k _).mp fun a ha => by
    change x₁₁ (Ideal.Quotient.mk IUm a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hu₂m_mem : u₂m ∈ uniSubgroup k k c.neg := (killsIdeal_unipotent_iff k _).mp fun a ha => by
    change x₂₁ (Ideal.Quotient.mk IUm a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hl₁_mem : l₁ ∈ leviSubgroup k k c := (killsIdeal_levi_iff k _).mp fun a ha => by
    change x₁₂ (Ideal.Quotient.mk pL (Ideal.Quotient.mk IL a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  have hl₂_mem : l₂ ∈ leviSubgroup k k c := (killsIdeal_levi_iff k _).mp fun a ha => by
    change x₂₂ (Ideal.Quotient.mk pL (Ideal.Quotient.mk IL a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  have hu₁p_mem : u₁p ∈ uniSubgroup k k c := (killsIdeal_unipotent_iff k _).mp fun a ha => by
    change x₁₃ (Ideal.Quotient.mk IUp a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hu₂p_mem : u₂p ∈ uniSubgroup k k c := (killsIdeal_unipotent_iff k _).mp fun a ha => by
    change x₂₃ (Ideal.Quotient.mk IUp a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hl_eq : l₁ = l * l₂ :=
    (huniq_decomp hu₁m_mem (mem_uniSubgroup_neg_conj_of_mem_leviSubgroup c hl_levi hu₂m_mem)
      hl₁_mem (mul_mem hl_levi hl₂_mem) hu₁p_mem hu₂p_mem (hg_eq1'.symm.trans hg_eq2')).2.1
  -- Pull `l₁ = l * l₂` back to `AL`: `lB = l₁B * l₂B⁻¹`!
  let πLB : A →ₐc[k] AL := Bialgebra.Quotient.mkBialgHom IL
  have hlB_eq : l₁B = lB * l₂B := by
    have hmul_comp : (WithConv.toConv ((lB * l₂B).ofConv.comp πLB.toAlgHom)) = l * l₂ := by
      -- Pullback along a bialgebra hom is a group homomorphism!
      let pullback : WithConv (AL →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
        { toFun := fun z => WithConv.toConv (z.ofConv.comp πLB.toAlgHom)
          map_one' := by
            apply WithConv.ext; apply AlgHom.ext; intro a
            change Coalgebra.counit (R := k) (πLB a) = Coalgebra.counit (R := k) a
            exact LinearMap.congr_fun πLB.counit_comp a
          map_mul' := fun z₁ z₂ => by
            apply WithConv.ext; apply AlgHom.ext; intro a
            change (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap
              (TensorProduct.map z₁.ofConv.toLinearMap z₂.ofConv.toLinearMap
                (Coalgebra.comul (R := k) (πLB.toLinearMap a))) =
              (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap
                (TensorProduct.map (z₁.ofConv.comp πLB.toAlgHom).toLinearMap
                  (z₂.ofConv.comp πLB.toAlgHom).toLinearMap (Coalgebra.comul (R := k) a))
            have hcom := LinearMap.congr_fun πLB.map_comp_comul a
            simp only [LinearMap.comp_apply] at hcom
            rw [← hcom, ← LinearMap.comp_apply (f := TensorProduct.map _ _), ← TensorProduct.map_comp]
            rfl }
      exact pullback.map_mul lB l₂B
    apply WithConv.ext; apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
    exact AlgHom.congr_fun (congrArg WithConv.ofConv (hl_eq.trans hmul_comp.symm)) a
  -- Both `l₁B` and `l₂B` factor through `AL0 = AL ⧸ pL`, so `lB = l₁B * l₂B⁻¹` kills `pL`!
  let π0 : AL →ₐc[k] AL0 := Bialgebra.Quotient.mkBialgHom pL
  have h10 : lB = WithConv.toConv ((l₁B0 * l₂B0⁻¹).ofConv.comp π0.toAlgHom) := by
    let pullback0 : WithConv (AL0 →ₐ[k] k) →* WithConv (AL →ₐ[k] k) :=
      { toFun := fun z => WithConv.toConv (z.ofConv.comp π0.toAlgHom)
        map_one' := by
          apply WithConv.ext; apply AlgHom.ext; intro b
          change Coalgebra.counit (R := k) (π0 b) = Coalgebra.counit (R := k) b
          exact LinearMap.congr_fun π0.counit_comp b
        map_mul' := fun z₁ z₂ => by
          apply WithConv.ext; apply AlgHom.ext; intro b
          change (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap
            (TensorProduct.map z₁.ofConv.toLinearMap z₂.ofConv.toLinearMap
              (Coalgebra.comul (R := k) (π0.toLinearMap b))) =
            (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap
              (TensorProduct.map (z₁.ofConv.comp π0.toAlgHom).toLinearMap
                (z₂.ofConv.comp π0.toAlgHom).toLinearMap (Coalgebra.comul (R := k) b))
          have hcom := LinearMap.congr_fun π0.map_comp_comul b
          simp only [LinearMap.comp_apply] at hcom
          rw [← hcom, ← LinearMap.comp_apply (f := TensorProduct.map _ _), ← TensorProduct.map_comp]
          rfl }
    have hmul0 : pullback0 (l₁B0 * l₂B0⁻¹) = l₁B * l₂B⁻¹ := by
      rw [map_mul, map_inv]; rfl
    change lB = pullback0 (l₁B0 * l₂B0⁻¹)
    rw [hmul0]
    exact (eq_mul_inv_of_mul_eq hlB_eq.symm)
  intro b hb
  rw [h10]
  change (l₁B0 * l₂B0⁻¹).ofConv (Ideal.Quotient.mk pL b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]

/-- **Connectedness of `P_G(c)`**: for any connected reduced finite-type Hopf algebra `A`
(`IsDomain A`) over `k = k̄` and any cocharacter `c : 𝔾_m → G`, `P_G(c) = Spec (A ⧸ dynamicParabolicIdeal k A c)`
is connected (`IsDomain (A ⧸ dynamicParabolicIdeal k A c)`)! -/
theorem isDomain_dynamicParabolic [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsDomain (A ⧸ dynamicParabolicIdeal k A c) := by
  let IP := dynamicParabolicIdeal k A c
  let IL := dynamicLeviIdeal k A c
  let IU := dynamicUnipotentIdeal k A c
  let AP := A ⧸ IP
  let AL := A ⧸ IL
  let AU := A ⧸ IU
  have _ : Algebra.FiniteType k AP :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IP) Ideal.Quotient.mk_surjective
  have _ : _root_.IsReduced AP := isReduced_dynamicParabolic c
  have _ : IsDomain AL := isDomain_dynamicLevi c
  have _ : IsDomain AU := isDomain_dynamicUnipotent c
  have _ : IsDomain (AL ⊗[k] AU) := isDomain_tensorProduct_of_isAlgClosed
  -- Build multiplication hom `μP : AP →ₐ[k] AL ⊗[k] AU`!
  let ιL : AL →ₐ[k] AL ⊗[k] AU := Algebra.TensorProduct.includeLeft
  let ιU : AU →ₐ[k] AL ⊗[k] AU := Algebra.TensorProduct.includeRight
  let gL : WithConv (A →ₐ[k] AL ⊗[k] AU) := WithConv.toConv (ιL.comp (Ideal.Quotient.mkₐ k IL))
  let gU : WithConv (A →ₐ[k] AL ⊗[k] AU) := WithConv.toConv (ιU.comp (Ideal.Quotient.mkₐ k IU))
  have hgL_par : gL ∈ parSubgroup k (AL ⊗[k] AU) c :=
    (killsIdeal_parabolic_iff (AL ⊗[k] AU) gL).mp fun a ha => by
      change ιL (Ideal.Quotient.mk IL a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c ha),
        map_zero]
  have hgU_par : gU ∈ parSubgroup k (AL ⊗[k] AU) c :=
    (killsIdeal_parabolic_iff (AL ⊗[k] AU) gU).mp fun a ha => by
      change ιU (Ideal.Quotient.mk IU a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c ha),
        map_zero]
  have hprod_kills : KillsIdeal k A IP (gL * gU) :=
    (killsIdeal_parabolic_iff (AL ⊗[k] AU) (gL * gU)).mpr (mul_mem hgL_par hgU_par)
  let μP : AP →ₐ[k] AL ⊗[k] AU := Ideal.Quotient.liftₐ IP (gL * gU).ofConv hprod_kills
  -- Show `μP` is INJECTIVE because `AP` is reduced and every `k`-point of `P_G(c)` factors as `l * u`!
  have hμP_inj : Function.Injective μP := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hb_ne
    obtain ⟨p0, hp0_ne⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := AP) hb_ne
    let p : WithConv (A →ₐ[k] k) := WithConv.toConv (p0.comp (Ideal.Quotient.mkₐ k IP))
    have hp_par : p ∈ parSubgroup k k c := (killsIdeal_parabolic_iff k p).mp fun a ha => by
      change p0 (Ideal.Quotient.mk IP a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    -- Factor `p = l' * u'` directly using `evalZeroT` and `dynCoeff_comp`!
    obtain ⟨ψ, hψ⟩ := hp_par
    let l' : WithConv (A →ₐ[k] k) := convPost k A (evalZeroT k k) ψ
    let u' : WithConv (A →ₐ[k] k) := l'⁻¹ * p
    have hlu' : p = l' * u' := by simp [u']
    have hl'_apply : ∀ a : A, l'.ofConv a = p.ofConv (dynCoeff k c 0 a) := fun a => by
      have h1 := congrArg (fun f : WithConv (A →ₐ[k] GmHopf k) => (f.ofConv a).coeff 0) hψ
      rw [orbitHom_coeff, convPost_ofConv_apply, polyT_coeff_zero] at h1
      rw [convPost_ofConv_apply]
      exact h1
    have hl'_mem : l' ∈ leviSubgroup k k c := by
      rw [mem_leviSubgroup_iff]
      intro a n hn
      rw [hl'_apply, dynCoeff_comp, ite_eq_right (fun h => absurd h hn), map_zero]
    have hu'_mem : u' ∈ uniSubgroup k k c := by
      let Ck : k →ₐ[k] Polynomial k := Polynomial.CAlgHom (R := k) (A := k)
      let ψu : WithConv (A →ₐ[k] Polynomial k) := convPost k A Ck l'⁻¹ * ψ
      refine ⟨ψu, SetLike.mem_coe.mpr (MonoidHom.mem_ker.mpr ?_), ?_⟩
      · dsimp only [ψu]
        rw [map_mul]
        have hC0 : convPost k A (evalZeroT k k) (convPost k A Ck l'⁻¹) = l'⁻¹ := by
          apply WithConv.ext; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply, convPost_ofConv_apply]
          exact Polynomial.aeval_C _ _
        rw [hC0]
        exact inv_mul_cancel l'
      · dsimp only [ψu, u']
        rw [map_mul, map_mul, hψ]
        congr 1
        rw [map_inv, map_inv, map_inv]
        congr 1
        rw [hl'_mem]
        apply WithConv.ext; apply AlgHom.ext; intro a
        dsimp only [Ck]
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        dsimp only [l']
        rw [convPost_ofConv_apply]
        change polyToLaurent k (Polynomial.C ((evalZeroT k k) (ψ.ofConv a))) =
          algebraMap k (GmHopf k) ((evalZeroT k k) (ψ.ofConv a))
        exact Polynomial.aeval_C _ _
    let lL : AL →ₐ[k] k := Ideal.Quotient.liftₐ IL l'.ofConv ((killsIdeal_levi_iff k l').mpr hl'_mem)
    let uU : AU →ₐ[k] k := Ideal.Quotient.liftₐ IU u'.ofConv ((killsIdeal_unipotent_iff k u').mpr hu'_mem)
    let lu : (AL ⊗[k] AU) →ₐ[k] k := Algebra.TensorProduct.lift lL uU (fun _ _ => Commute.all _ _)
    have hcomp : lu.comp μP = p0 := by
      apply Ideal.Quotient.algHom_ext
      have h1 : WithConv.toConv ((lu.comp μP).comp (Ideal.Quotient.mkₐ k IP)) =
          convPost k A lu (gL * gU) := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        exact (convPost_ofConv_apply k lu (gL * gU) a).symm
      have h2 : convPost k A lu (gL * gU) = l' * u' := by
        rw [map_mul]
        congr 1
        · apply WithConv.ext; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply]
          change lu (Ideal.Quotient.mk IL a ⊗ₜ[k] (1 : AU)) = l'.ofConv a
          rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
        · apply WithConv.ext; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply]
          change lu ((1 : AL) ⊗ₜ[k] Ideal.Quotient.mk IU a) = u'.ofConv a
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
      have h3 : WithConv.toConv ((lu.comp μP).comp (Ideal.Quotient.mkₐ k IP)) = p :=
        h1.trans (h2.trans hlu'.symm)
      exact congrArg WithConv.ofConv h3
    apply hp0_ne
    rw [← AlgHom.congr_fun hcomp b, AlgHom.comp_apply, hb, map_zero]
  exact Function.Injective.isDomain μP.toRingHom hμP_inj

end OpenCellAndConnectedness

/-! ### Section 6: Generic Cocharacter for a Split Torus and Connectedness of `C_G(S)` -/

section TorusCentralizerConnected

open scoped MonObj

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Geometric-series bound used for base-`N` weight separation: for `B ≥ 1` and `N = 2*B + 1`,
`∑_{t < d} B * N^t < N^d`! -/
private lemma sum_baseN_lt (B d : ℕ) (hB : 1 ≤ B) :
    ∑ t ∈ Finset.range d, (B : ℤ) * ((2 * B + 1 : ℕ) : ℤ) ^ t < ((2 * B + 1 : ℕ) : ℤ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hpow : (0 : ℤ) ≤ ((2 * B + 1 : ℕ) : ℤ) ^ d := pow_nonneg (Nat.cast_nonneg _) _
    have hcast : ((2 * B + 1 : ℕ) : ℤ) = 2 * (B : ℤ) + 1 := by push_cast; ring
    have hB' : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    rw [hcast] at ih hpow ⊢
    nlinarith

/-- Given any `φ : A →ₐc[k] DiagHopf k (DiagM.{u} r)` (a homomorphism from a split torus `S` to `G`),
there exists a cocharacter `c : 𝔾_m → G` factoring through `S` such that
`diagCentralizerIdeal k A φ = dynamicLeviIdeal k A c`! -/
theorem exists_cochar_diagCentralizerIdeal_eq_dynamicLevi [Algebra.FiniteType k A]
    {r : ℕ} (φ : A →ₐc[k] DiagHopf k (DiagM.{u} r)) :
    ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      diagCentralizerIdeal k A φ = dynamicLeviIdeal k A c := by
  classical
  obtain ⟨T, hT⟩ := ‹Algebra.FiniteType k A›.out
  let W : Finset (DiagM.{u} r) := T.biUnion fun a => (diagUnivOrbit φ a).coeff.support
  let B0 : ℕ := (∑ m ∈ W, ∑ i : Fin r, (m.down i).natAbs) + 1
  let B : ℕ := 2 * B0
  let N : ℕ := 2 * B + 1
  -- Linear form `χ : DiagM.{u} r →+ ℤ`, `m ↦ ∑ i : Fin r, m.down i * N ^ (i : ℕ)`!
  let χ : DiagM.{u} r →+ ℤ :=
    { toFun := fun m => ∑ i : Fin r, m.down i * (N : ℤ) ^ (i : ℕ)
      map_zero' := by simp
      map_add' := fun m₁ m₂ => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (m₁.down i + m₂.down i) * _ = _
        ring }
  -- Key separation property: `χ` is INJECTIVE on `insert 0 W`!
  have hχ_inj : ∀ m₁ ∈ insert (0 : DiagM.{u} r) W, ∀ m₂ ∈ insert (0 : DiagM.{u} r) W,
      χ m₁ = χ m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    let d : DiagM.{u} r := m₁ - m₂
    have hχd : χ d = 0 := by rw [map_sub, heq, sub_self]
    have hd_bound : ∀ i : Fin r, |(d.down i)| ≤ (B : ℤ) := fun i => by
      have hbnd : ∀ m ∈ insert (0 : DiagM.{u} r) W, |(m.down i)| ≤ (B0 : ℤ) := fun m hm => by
        rcases Finset.mem_insert.mp hm with rfl | hmW
        · change |(0 : ℤ)| ≤ _; simp
        · have h1 : (m.down i).natAbs ≤ ∑ j : Fin r, (m.down j).natAbs :=
            Finset.single_le_sum (f := fun j : Fin r => (m.down j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have h2 : (∑ j : Fin r, (m.down j).natAbs) ≤ ∑ m' ∈ W, ∑ j : Fin r, (m'.down j).natAbs :=
            Finset.single_le_sum (f := fun m' : DiagM.{u} r => ∑ j : Fin r, (m'.down j).natAbs)
              (fun _ _ => Nat.zero_le _) hmW
          have h3 : (m.down i).natAbs ≤ B0 := by omega
          rw [Int.abs_eq_natAbs]
          exact_mod_cast h3
      have htri : |m₁.down i - m₂.down i| ≤ |m₁.down i| + |m₂.down i| := abs_sub _ _
      have h1 := hbnd m₁ hm₁
      have h2 := hbnd m₂ hm₂
      change |m₁.down i - m₂.down i| ≤ ((2 * B0 : ℕ) : ℤ)
      omega
    suffices hd0 : d = 0 from sub_eq_zero.mp hd0
    by_contra hd_ne
    let S_nz : Finset (Fin r) := Finset.univ.filter (fun i => d.down i ≠ 0)
    have hSnz_ne : S_nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hd_ne
      apply ULift.ext; funext i
      by_contra hi
      have hmem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at hmem; exact Finset.notMem_empty i hmem
    let j : Fin r := S_nz.max' hSnz_ne
    have hj_ne : d.down j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hSnz_ne)).2
    have hgt_zero : ∀ i : Fin r, j < i → d.down i = 0 := fun i hi => by
      by_contra hne
      have hmem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact not_le_of_gt hi (Finset.le_max' S_nz i hmem)
    -- Split `χ d = d.down j * N^j + ∑_{i < j} d.down i * N^i`!
    have hsplit : χ d = d.down j * (N : ℤ) ^ (j : ℕ) +
        ∑ i ∈ Finset.univ.filter (· < j), d.down i * (N : ℤ) ^ (i : ℕ) := by
      change ∑ i : Fin r, d.down i * (N : ℤ) ^ (i : ℕ) = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      refine (Finset.sum_subset (fun i hi => Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩)
        fun i hi hnot => ?_).symm
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have hnotlt : ¬ i < j := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have hgt : j < i := lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      rw [hgt_zero i hgt, zero_mul]
    have htail_le : |∑ i ∈ Finset.univ.filter (· < j), d.down i * (N : ℤ) ^ (i : ℕ)| ≤
        ∑ t ∈ Finset.range (j : ℕ), (B : ℤ) * (N : ℤ) ^ t := by
      calc |∑ i ∈ Finset.univ.filter (· < j), d.down i * (N : ℤ) ^ (i : ℕ)|
          ≤ ∑ i ∈ Finset.univ.filter (· < j), |d.down i * (N : ℤ) ^ (i : ℕ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.filter (· < j), |d.down i| * (N : ℤ) ^ (i : ℕ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (a := (N : ℤ) ^ (i : ℕ)) (pow_nonneg (Nat.cast_nonneg N) _)]
        _ ≤ ∑ i ∈ Finset.univ.filter (· < j), (B : ℤ) * (N : ℤ) ^ (i : ℕ) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hd_bound i) (pow_nonneg (Nat.cast_nonneg N) _)
        _ = ∑ t ∈ Finset.range (j : ℕ), (B : ℤ) * (N : ℤ) ^ t := by
            refine Finset.sum_bij (fun (i : Fin r) _ => (i : ℕ)) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro t ht
              have htr : t < r := lt_trans (Finset.mem_range.mp ht) j.2
              exact ⟨⟨t, htr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩
            · intro i _; rfl
    have htail_lt : |∑ i ∈ Finset.univ.filter (· < j), d.down i * (N : ℤ) ^ (i : ℕ)| < (N : ℤ) ^ (j : ℕ) :=
      lt_of_le_of_lt htail_le (sum_baseN_lt B (j : ℕ) (by omega))
    have hlead_ge : (N : ℤ) ^ (j : ℕ) ≤ |d.down j * (N : ℤ) ^ (j : ℕ)| := by
      have hNp : (0 : ℤ) ≤ (N : ℤ) ^ (j : ℕ) := pow_nonneg (Nat.cast_nonneg N) _
      rw [abs_mul, abs_of_nonneg hNp]
      have h1 : (1 : ℤ) ≤ |d.down j| := Int.one_le_abs hj_ne
      nlinarith
    have hEq_abs : |d.down j * (N : ℤ) ^ (j : ℕ)| =
        |∑ i ∈ Finset.univ.filter (· < j), d.down i * (N : ℤ) ^ (i : ℕ)| := by
      have hneg : d.down j * (N : ℤ) ^ (j : ℕ) =
          -(∑ i ∈ Finset.univ.filter (· < j), d.down i * (N : ℤ) ^ (i : ℕ)) := by linarith
      rw [hneg, abs_neg]
    linarith
  -- Construct the bialgebra hom `ψχ : DiagHopf k (DiagM.{u} r) →ₐc[k] GmHopf k` induced by `χ`!
  let mapχT : ∀ (R : Type u) [CommRing R] [Algebra k R],
      AddMonoidAlgebra R (DiagM.{u} r) →ₐ[k] GmHopf R := fun R _ _ =>
    AddMonoidAlgebra.liftNCAlgHom (AddMonoidAlgebra.singleZeroAlgHom (R := k) (A := R))
      { toFun := fun m => AddMonoidAlgebra.single (χ (Multiplicative.toAdd m)) (1 : R)
        map_one' := by
          change AddMonoidAlgebra.single (χ 0) (1 : R) = 1
          rw [map_zero, ← AddMonoidAlgebra.one_def]
        map_mul' := fun m₁ m₂ => by
          change AddMonoidAlgebra.single (χ (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) (1 : R) =
            AddMonoidAlgebra.single (χ (Multiplicative.toAdd m₁)) (1 : R) *
              AddMonoidAlgebra.single (χ (Multiplicative.toAdd m₂)) (1 : R)
          rw [map_add, AddMonoidAlgebra.single_mul_single, one_mul] }
      (fun _ _ => Commute.all _ _)
  have hmapχT_single : ∀ (R : Type u) [CommRing R] [Algebra k R] (m : DiagM.{u} r) (x : R),
      mapχT R (AddMonoidAlgebra.single m x) = AddMonoidAlgebra.single (χ m) x := fun R _ _ m x => by
    simp only [mapχT, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    change AddMonoidAlgebra.single (0 : ℤ) x * AddMonoidAlgebra.single (χ m) (1 : R) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  let ψχ : DiagHopf k (DiagM.{u} r) →ₐc[k] GmHopf k :=
    { __ := mapχT k
      map_smul' := fun r x => map_smul (mapχT k) r x
      counit_comp := by
        apply AddMonoidAlgebra.lhom_ext'; intro m
        apply LinearMap.ext_ring
        change Coalgebra.counit (R := k) (mapχT k (AddMonoidAlgebra.single m (1 : k))) =
          Coalgebra.counit (R := k) (AddMonoidAlgebra.single m (1 : k))
        rw [hmapχT_single, AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
      map_comp_comul := by
        apply AddMonoidAlgebra.lhom_ext'; intro m
        apply LinearMap.ext_ring
        change TensorProduct.map (mapχT k).toLinearMap (mapχT k).toLinearMap
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k))) =
          Coalgebra.comul (R := k) (mapχT k (AddMonoidAlgebra.single m (1 : k)))
        rw [hmapχT_single, AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
          TensorProduct.map_tmul, TensorProduct.map_tmul]
        simp only [AddMonoidAlgebra.lsingle_apply, AlgHom.toLinearMap_apply]
        rw [hmapχT_single] }
  let ψc : A →ₐc[k] GmHopf k := ψχ.comp φ
  let c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) :=
    ⟨hopfSpecHom k (CommHopfAlgCat.ofHom ψc)⟩
  have hcochar_eq : cocharBialgHom c = ψc := by
    apply BialgHom.ext; intro a
    change (cocharBialgHom c).toAlgHom a = ψc.toAlgHom a
    rw [cocharBialgHom_toAlgHom]
    have h1 : cocharAlg k c = ψc.toAlgHom := by
      apply WithConv.toConv_injective
      apply (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).injective
      rw [mapMulEquiv_cocharAlg]
      ext1; rfl
    exact AlgHom.congr_fun h1 a
  -- Compare `orbitHom k R c g` with `convPost k A (mapχT R) (diagOrbitHom R φ g)`!
  have horb_map : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : WithConv (A →ₐ[k] R)),
      orbitHom k R c g = convPost k A (mapχT R) (diagOrbitHom R φ g) := fun R _ _ g => by
    dsimp only [orbitHom, diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv]
    have hchar : cocharT k R c = convPost k A (mapχT R) (diagCharT R φ) := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, cocharT_ofConv_eq, hcochar_eq]
      change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R) (mapχT k (φ a)) =
        mapχT R (AddMonoidAlgebra.mapAlgHom (DiagM.{u} r) (Algebra.ofId k R) (φ a))
      have hcomp : (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R)).comp (mapχT k) =
          (mapχT R).comp (AddMonoidAlgebra.mapAlgHom (DiagM.{u} r) (Algebra.ofId k R)) := by
        apply AddMonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro m
          change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R)
              (mapχT k (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : k))) =
            mapχT R (AddMonoidAlgebra.mapAlgHom (DiagM.{u} r) (Algebra.ofId k R)
              (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : k)))
          rw [hmapχT_single, AddMonoidAlgebra.mapAlgHom_single, map_one,
            AddMonoidAlgebra.mapAlgHom_single, map_one, hmapχT_single]
        · exact Subsingleton.elim _ _
      exact AlgHom.congr_fun hcomp (φ a)
    have hconst : convPost k A (laurentConst k R) g =
        convPost k A (mapχT R) (convPost k A AddMonoidAlgebra.singleZeroAlgHom g) := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      change AddMonoidAlgebra.single (0 : ℤ) (g.ofConv a) =
        mapχT R (AddMonoidAlgebra.single (0 : DiagM.{u} r) (g.ofConv a))
      rw [hmapχT_single, map_zero]
    rw [hchar, hconst]
  -- Now prove `diagCentralizerIdeal k A φ = dynamicLeviIdeal k A c`!
  refine ⟨c, le_antisymm ?_ ?_⟩
  · -- `diagCentralizerIdeal k A φ ≤ dynamicLeviIdeal k A c`:
    -- Check that the universal point `π : A →ₐ[k] A ⧸ dynamicLeviIdeal k A c` kills `diagCentralizerIdeal`!
    let IL := dynamicLeviIdeal k A c
    let B := A ⧸ IL
    let π : WithConv (A →ₐ[k] B) := WithConv.toConv (Ideal.Quotient.mkₐ k IL)
    have hπ_levi : π ∈ leviSubgroup k B c :=
      (killsIdeal_levi_iff B π).mp fun x hx => by
        change Ideal.Quotient.mk IL x = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hπ_diag : diagOrbitHom B φ π = convPost k A AddMonoidAlgebra.singleZeroAlgHom π := by
      apply WithConv.ext
      -- Two `k`-algebra homs out of `A` agree everywhere iff they agree on the generating set `T`!
      have hsub : Algebra.adjoin k (T : Set A) ≤
          AlgHom.equalizer (diagOrbitHom B φ π).ofConv
            (convPost k A AddMonoidAlgebra.singleZeroAlgHom π).ofConv := by
        rw [Algebra.adjoin_le_iff]
        intro a haT
        rw [SetLike.mem_coe, AlgHom.mem_equalizer, convPost_ofConv_apply]
        change (diagOrbitHom B φ π).ofConv a = AddMonoidAlgebra.single (0 : DiagM.{u} r) (π.ofConv a)
        -- Step A: For every `m ≠ 0`, `((diagOrbitHom B φ π).ofConv a).coeff m = 0`!
        have hcoeff_ne : ∀ m : DiagM.{u} r, m ≠ 0 →
            ((diagOrbitHom B φ π).ofConv a).coeff m = 0 := fun m hm => by
          rw [diagOrbitHom_coeff]
          by_cases hms : m ∈ (diagUnivOrbit φ a).coeff.support
          · have hmW : m ∈ W := Finset.mem_biUnion.mpr ⟨a, haT, hms⟩
            have hχm_ne : χ m ≠ 0 := fun h0 =>
              hm (hχ_inj m (Finset.mem_insert_of_mem hmW) 0 (Finset.mem_insert_self _ _) (h0.trans (map_zero χ).symm))
            -- Compute `dynCoeff k c (χ m) a = diagConjCoeff φ m a`!
            have hdyn_eq : dynCoeff k c (χ m) a = diagConjCoeff φ m a := by
              change ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff (χ m) =
                (diagUnivOrbit φ a).coeff m
              rw [horb_map A, convPost_ofConv_apply]
              have hcoeff_map : ∀ (f : AddMonoidAlgebra A (DiagM.{u} r)),
                  (∀ m' ∈ f.coeff.support, m' ∈ W) →
                  (mapχT A f).coeff (χ m) = f.coeff m := fun f hfW => by
                have hfa : f = ∑ m' ∈ f.coeff.support, AddMonoidAlgebra.single m' (f.coeff m') := by
                  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
                  have hs : ∀ (s : Finset (DiagM.{u} r)) (g : DiagM.{u} r → AddMonoidAlgebra A (DiagM.{u} r)),
                      (∑ x ∈ s, g x).coeff q = ∑ x ∈ s, (g x).coeff q := by
                    intro s g
                    induction s using Finset.cons_induction with
                    | empty => simp
                    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, add_apply, ih]
                  rw [hs]
                  simp_rw [AddMonoidAlgebra.coeff_single]
                  by_cases hq : q ∈ f.coeff.support
                  · rw [Finset.sum_eq_single q (fun x _ hxq => Finsupp.single_eq_of_ne (Ne.symm hxq))
                      (fun h => absurd hq h), Finsupp.single_eq_same]
                  · rw [Finsupp.notMem_support_iff.mp hq]
                    exact (Finset.sum_eq_zero fun x hx =>
                      Finsupp.single_eq_of_ne (fun h : q = x => hq (h ▸ hx))).symm
                conv_lhs => rw [hfa]
                rw [map_sum]
                have hsZ : ∀ (s : Finset (DiagM.{u} r)) (g : DiagM.{u} r → GmHopf A),
                    (∑ x ∈ s, g x).coeff (χ m) = ∑ x ∈ s, (g x).coeff (χ m) := by
                  intro s g
                  induction s using Finset.cons_induction with
                  | empty => simp
                  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, add_apply, ih]
                rw [hsZ]
                simp_rw [hmapχT_single, AddMonoidAlgebra.coeff_single]
                by_cases hmf : m ∈ f.coeff.support
                · rw [Finset.sum_eq_single m (fun m' hm' hne => Finsupp.single_eq_of_ne (fun heq =>
                    hne (hχ_inj m' (Finset.mem_insert_of_mem (hfW m' hm')) m
                      (Finset.mem_insert_of_mem hmW) heq.symm)))
                    (fun h => absurd hmf h), Finsupp.single_eq_same]
                · rw [Finsupp.notMem_support_iff.mp hmf]
                  exact Finset.sum_eq_zero fun m' hm' => Finsupp.single_eq_of_ne (fun heq =>
                    hmf (hχ_inj m' (Finset.mem_insert_of_mem (hfW m' hm')) m
                      (Finset.mem_insert_of_mem hmW) heq.symm ▸ hm'))
              exact hcoeff_map (diagUnivOrbit φ a) (fun m' hm' => Finset.mem_biUnion.mpr ⟨a, haT, hm'⟩)
            rw [← hdyn_eq]
            exact (mem_leviSubgroup_iff k B c π).mp hπ_levi a (χ m) hχm_ne
          · change π.ofConv ((diagUnivOrbit φ a).coeff m) = 0
            rw [Finsupp.notMem_support_iff.mp hms, map_zero]
        -- Step B: Deduce `((diagOrbitHom B φ π).ofConv a).coeff 0 = π.ofConv a` by evaluating at `1`!
        let ev1 : AddMonoidAlgebra B (DiagM.{u} r) →ₐ[k] B :=
          AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k B) (1 : Multiplicative (DiagM.{u} r) →* B)
            (fun _ _ => Commute.all _ _)
        have hev1_single : ∀ (m : DiagM.{u} r) (b : B), ev1 (AddMonoidAlgebra.single m b) = b :=
          fun m b => by simp [ev1]
        have hev1_orb : convPost k A ev1 (diagOrbitHom B φ π) = π := by
          dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [map_mul, map_mul, map_inv]
          have h1 : convPost k A ev1 (diagCharT B φ) = 1 := by
            apply WithConv.ext; apply AlgHom.ext; intro x
            rw [convPost_ofConv_apply]
            have hcomp : ev1.comp (AddMonoidAlgebra.mapAlgHom (DiagM.{u} r) (Algebra.ofId k B)) =
                (Algebra.ofId k B).comp (Bialgebra.counitAlgHom k (DiagHopf k (DiagM.{u} r))) := by
              apply AddMonoidAlgebra.algHom_ext'
              · apply MonoidHom.ext; intro m
                change ev1 (AddMonoidAlgebra.mapAlgHom (DiagM.{u} r) (Algebra.ofId k B)
                    (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : k))) =
                  algebraMap k B (Coalgebra.counit (R := k) (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : k)))
                rw [AddMonoidAlgebra.mapAlgHom_single, map_one, hev1_single, AddMonoidAlgebra.counit_single,
                  Bialgebra.counit_one, map_one]
              · exact Subsingleton.elim _ _
            change ev1 (AddMonoidAlgebra.mapAlgHom (DiagM.{u} r) (Algebra.ofId k B) (φ x)) =
              algebraMap k B (Coalgebra.counit (R := k) x)
            rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
            change algebraMap k B (Coalgebra.counit (R := k) (φ x)) = _
            have hc := LinearMap.congr_fun φ.counit_comp x
            simp only [LinearMap.comp_apply] at hc
            exact congrArg (algebraMap k B) hc
          have h2 : convPost k A ev1 (convPost k A AddMonoidAlgebra.singleZeroAlgHom π) = π := by
            apply WithConv.ext; apply AlgHom.ext; intro x
            rw [convPost_ofConv_apply, convPost_ofConv_apply]
            exact hev1_single 0 (π.ofConv x)
          rw [h1, h2, one_mul, inv_one, mul_one]
        have hev1_a := AlgHom.congr_fun (congrArg WithConv.ofConv hev1_orb) a
        rw [convPost_ofConv_apply] at hev1_a
        have hfa : (diagOrbitHom B φ π).ofConv a =
            ∑ m ∈ ((diagOrbitHom B φ π).ofConv a).coeff.support,
              AddMonoidAlgebra.single m (((diagOrbitHom B φ π).ofConv a).coeff m) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
          have hs : ∀ (s : Finset (DiagM.{u} r)) (g : DiagM.{u} r → AddMonoidAlgebra B (DiagM.{u} r)),
              (∑ x ∈ s, g x).coeff q = ∑ x ∈ s, (g x).coeff q := by
            intro s g
            induction s using Finset.cons_induction with
            | empty => simp
            | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, add_apply, ih]
          rw [hs]
          simp_rw [AddMonoidAlgebra.coeff_single]
          by_cases hq : q ∈ ((diagOrbitHom B φ π).ofConv a).coeff.support
          · rw [Finset.sum_eq_single q (fun x _ hxq => Finsupp.single_eq_of_ne (Ne.symm hxq))
              (fun h => absurd hq h), Finsupp.single_eq_same]
          · rw [Finsupp.notMem_support_iff.mp hq]
            exact (Finset.sum_eq_zero fun x hx =>
              Finsupp.single_eq_of_ne (fun h : q = x => hq (h ▸ hx))).symm
        have hsingle0 : (diagOrbitHom B φ π).ofConv a =
            AddMonoidAlgebra.single (0 : DiagM.{u} r) (((diagOrbitHom B φ π).ofConv a).coeff 0) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
          rw [AddMonoidAlgebra.coeff_single]
          by_cases hm : m = 0
          · subst hm; simp
          · rw [Finsupp.single_eq_of_ne hm, hcoeff_ne m hm]
        rw [hsingle0, hev1_single] at hev1_a
        rw [hsingle0, hev1_a]
      apply AlgHom.ext; intro a
      exact hsub (hT.symm ▸ Algebra.mem_top)
    have hkill := (killsIdeal_diagCentralizerIdeal_iff B φ π).mpr hπ_diag
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hkill x hx)
  · -- `dynamicLeviIdeal k A c ≤ diagCentralizerIdeal k A φ`: always holds since `c` factors through `S`!
    let ID := diagCentralizerIdeal k A φ
    let B := A ⧸ ID
    let π : WithConv (A →ₐ[k] B) := WithConv.toConv (Ideal.Quotient.mkₐ k ID)
    have hπ_diag : diagOrbitHom B φ π = convPost k A AddMonoidAlgebra.singleZeroAlgHom π :=
      (killsIdeal_diagCentralizerIdeal_iff B φ π).mp fun x hx => by
        change Ideal.Quotient.mk ID x = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hπ_levi : orbitHom k B c π = convPost k A (laurentConst k B) π := by
      rw [horb_map B, hπ_diag]
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      change mapχT B (AddMonoidAlgebra.single (0 : DiagM.{u} r) (π.ofConv a)) =
        AddMonoidAlgebra.single (0 : ℤ) (π.ofConv a)
      rw [hmapχT_single, map_zero]
    have hkill := (killsIdeal_levi_iff B π).mpr hπ_levi
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hkill x hx)

/-- **Torus centralizers are dynamic Levis**: for any finite-type Hopf algebra `A` over `k` and
any split torus closed subgroup `S = Spec (A ⧸ J)` (`e : (A ⧸ J) ≃ₐc[k] DiagHopf k (DiagM.{u} r)`),
there exists a cocharacter `c : 𝔾_m → G` such that `centralizerIdeal k A J = dynamicLeviIdeal k A c`! -/
theorem exists_cochar_centralizer_splitTorus_eq_dynamicLevi [Algebra.FiniteType k A]
    (J : Ideal A) [J.IsHopfIdeal k] {r : ℕ} (e : (A ⧸ J) ≃ₐc[k] DiagHopf k (DiagM.{u} r)) :
    ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      centralizerIdeal k A J = dynamicLeviIdeal k A c := by
  rw [centralizerIdeal_eq_diagCentralizerIdeal J e]
  exact exists_cochar_diagCentralizerIdeal_eq_dynamicLevi _

/-- **Connectedness & smoothness of torus centralizers**: for any connected smooth affine group
`G = Spec A` (`[IsDomain A]`) over `k = k̄` and any split torus closed subgroup `S = Spec (A ⧸ J)`,
`C_G(S) = Spec (A ⧸ centralizerIdeal k A J)` is connected (`IsDomain`), smooth, and reduced! -/
theorem isDomain_centralizer_of_splitTorus [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (J : Ideal A) [J.IsHopfIdeal k] {r : ℕ} (e : (A ⧸ J) ≃ₐc[k] DiagHopf k (DiagM.{u} r)) :
    IsDomain (A ⧸ centralizerIdeal k A J) := by
  obtain ⟨c, hc⟩ := exists_cochar_centralizer_splitTorus_eq_dynamicLevi J e
  rw [hc]
  exact isDomain_dynamicLevi c

section TorusBialgEquiv

open scoped MonoidalCategory

/-- Extract a bialgebra equivalence `B ≃ₐc[k] DiagHopf k (DiagM.{u} r)` from `IsTorus k (Spec B)`
over an algebraically closed field `k`! -/
theorem exists_bialgEquiv_diagHopf_of_isTorus [IsAlgClosed k]
    {B : Type u} [CommRing B] [HopfAlgebra k B]
    (hT : IsTorus k ((Spec ↧B).asOver (Spec ↧k))) :
    ∃ r : ℕ, Nonempty (B ≃ₐc[k] DiagHopf k (DiagM.{u} r)) := by
  obtain ⟨r, e, he⟩ := (isTorus_iff_isSplitTorus_of_isAlgClosed ((Spec ↧B).asOver (Spec ↧k))).mp hT
  have _ : IsMonHom e.hom := he
  -- `e.inv` is also a group scheme homomorphism (`IsMonHom e.inv`)!
  have _ : IsMonHom e.inv :=
    { one_hom := by
        have h1 : η[(Spec ↧B).asOver (Spec ↧k)] ≫ e.hom = η[SplitTorus k r] := IsMonHom.one_hom e.hom
        calc η[SplitTorus k r] ≫ e.inv
            = (η[(Spec ↧B).asOver (Spec ↧k)] ≫ e.hom) ≫ e.inv := by rw [h1]
          _ = η[(Spec ↧B).asOver (Spec ↧k)] := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      mul_hom := by
        have h1 : μ[(Spec ↧B).asOver (Spec ↧k)] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[SplitTorus k r] :=
          IsMonHom.mul_hom e.hom
        calc μ[SplitTorus k r] ≫ e.inv
            = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ[SplitTorus k r] ≫ e.inv := by
                rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
          _ = ((e.inv ≫ e.hom) ⊗ₘ (e.inv ≫ e.hom)) ≫ μ[SplitTorus k r] ≫ e.inv := by
                rw [e.inv_hom_id]
          _ = (e.inv ⊗ₘ e.inv) ≫ ((e.hom ⊗ₘ e.hom) ≫ μ[SplitTorus k r]) ≫ e.inv := by
                rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
          _ = (e.inv ⊗ₘ e.inv) ≫ (μ[(Spec ↧B).asOver (Spec ↧k)] ≫ e.hom) ≫ e.inv := by rw [← h1]
          _ = (e.inv ⊗ₘ e.inv) ≫ μ[(Spec ↧B).asOver (Spec ↧k)] := by
                rw [Category.assoc, e.hom_inv_id, Category.comp_id] }
  let φ : CommHopfAlgCat.of k (DiagHopf k (DiagM.{u} r)) ⟶ CommHopfAlgCat.of k B :=
    hopfSpecPreimage k e.hom
  let ψ : CommHopfAlgCat.of k B ⟶ CommHopfAlgCat.of k (DiagHopf k (DiagM.{u} r)) :=
    hopfSpecPreimage k e.inv
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply Quiver.Hom.op_inj
    apply (hopfSpec.fullyFaithful (R := ↧k)).map_injective
    rw [op_comp, CategoryTheory.Functor.map_comp, op_id, CategoryTheory.Functor.map_id]
    apply InducedCategory.hom_ext
    ext1
    change hopfSpecHom k ψ ≫ hopfSpecHom k φ = 𝟙 _
    rw [hopfSpec_map_preimage k e.inv, hopfSpec_map_preimage k e.hom]
    exact e.inv_hom_id
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply Quiver.Hom.op_inj
    apply (hopfSpec.fullyFaithful (R := ↧k)).map_injective
    rw [op_comp, CategoryTheory.Functor.map_comp, op_id, CategoryTheory.Functor.map_id]
    apply InducedCategory.hom_ext
    ext1
    change hopfSpecHom k φ ≫ hopfSpecHom k ψ = 𝟙 _
    rw [hopfSpec_map_preimage k e.hom, hopfSpec_map_preimage k e.inv]
    exact e.hom_inv_id
  refine ⟨r, ⟨{
    __ := ψ.hom
    invFun := φ.hom
    left_inv := fun b => by
      change (ψ ≫ φ).hom b = b
      rw [hψφ]; rfl
    right_inv := fun x => by
      change (φ ≫ ψ).hom x = x
      rw [hφψ]; rfl }⟩⟩

end TorusBialgEquiv

/-- **Torus centralizers are dynamic Levis (using `IsTorus`)**: for any torus closed subgroup
`S = Spec (A ⧸ J)` in a finite-type affine group `G = Spec A` over `k = k̄`,
there exists a cocharacter `c : 𝔾_m → G` with `centralizerIdeal k A J = dynamicLeviIdeal k A c`! -/
theorem exists_cochar_centralizer_isTorus_eq_dynamicLevi [IsAlgClosed k] [Algebra.FiniteType k A]
    (J : Ideal A) [J.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) :
    ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      centralizerIdeal k A J = dynamicLeviIdeal k A c := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  exact exists_cochar_centralizer_splitTorus_eq_dynamicLevi J e

/-- **Connectedness of torus centralizers (using `IsTorus`)**: for any connected smooth affine
group `G = Spec A` (`[IsDomain A]`) over `k = k̄` and any torus closed subgroup `S = Spec (A ⧸ J)`,
`C_G(S) = Spec (A ⧸ centralizerIdeal k A J)` is connected (`IsDomain`), smooth, and reduced! -/
theorem isDomain_centralizer_of_isTorus [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (J : Ideal A) [J.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) :
    IsDomain (A ⧸ centralizerIdeal k A J) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  exact isDomain_centralizer_of_splitTorus J e

/-- **Smoothness of torus centralizers (using `IsTorus`)**. -/
theorem formallySmooth_centralizer_of_isTorus [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (J : Ideal A) [J.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) :
    Algebra.FormallySmooth k (A ⧸ centralizerIdeal k A J) := by
  have _ : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  exact formallySmooth_centralizer_of_diagEquiv J e

end TorusCentralizerConnected

end GroupScheme
end AlgebraicGeometry

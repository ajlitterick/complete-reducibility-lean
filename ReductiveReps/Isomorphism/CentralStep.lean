/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.TranslationField
import ReductiveReps.Isomorphism.CoverGroup
import ReductiveReps.Isomorphism.IsogenyData
import ReductiveReps.Isomorphism.SemisimpleGeneration
import AlgGroups.Structure.FixedPoints.InvariantEigenReps

/-!
# Central isogenies which divide a character

* `isCentralStep_of_curves`: an isogeny `π : G' → G` onto a semisimple group is central, and an isomorphism on root subgroups, if the simple root subgroups lift.
* `exists_centralStep`: **if `χ` is a dominant character of the maximal torus `T` of a semisimple group `G` with labels divisible by `ℓ > 0`, then there is such an
  isogeny `π : G' → G` such that `χ ∘ π = ℓ χ'` for a character `χ'` of the maximal torus of `G'`.**
-/

set_option linter.unusedSectionVars false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic KummerExtension Polynomial

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} {b : (reductiveRootDatum I hred hT).Base}

section Curves

variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A'] {f : A →ₐc[k] A'}
  {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] {hred' : IsReductive k (Spec[k] A')} {hT' : IsMaxTorusIdeal k A' I'} {hle : I ≤ I'.comap f}

/-- An isogeny onto a semisimple group is a central isogeny if the simple root subgroups lift. -/
theorem isCentralStep_of_curves (hss : IsSemisimpleGroup I hred hT) (P : Pinning b) (hf : Function.Injective f)
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) (hI : I'.comap f = I)
    (hψ : ∀ i : b.support, ∃ ψ : A' →ₐ[k] k[X], (∀ a, (ψ a).coeff 0 = Coalgebra.counit (R := k) a) ∧ ∀ s a, (ψ (f a)).eval s = (P.x i s).ofConv a) :
    IsCentralStep f I I' hred hred' hT hT' hle := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have hs := kPointsPullHom_surjective_of_injective f hf
  let q : ∀ β : CharLattice k I, β ∈ rootSet I hT.isTorus → Prop := fun β hβ => ∃ ψ : A' →ₐ[k] k[X], (∀ a, (ψ a).coeff 0 = Coalgebra.counit (R := k) a) ∧
    ∃ r : k, r ≠ 0 ∧ ∀ s a, (ψ (f a)).eval s = (rootPt I hred hT hβ (r * s)).ofConv a
  have hrefl : ∀ (j : b.support) {β β₁ : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) (hβ₁ : β₁ ∈ rootSet I hT.isTorus),
      (weylRootDatum I hred hT).s j.1.1 • β = β₁ → q β hβ → q β₁ hβ₁ := by
    rintro j β β₁ hβ hβ₁ h ⟨ψ, h0, r, hr, hd⟩
    obtain ⟨r', hr', hconj⟩ := exists_conj_rootPt_of_smul_eq I hred hT hβ hβ₁ (P.n j) (by rw [← h, ← P.mk_eq j]; rfl)
    obtain ⟨n', hn'⟩ := hs (P.n j).1
    refine ⟨ψ.comp (conjAlgEquiv n').toAlgHom, fun a => (h0 _).trans (counit_conjAlgEquiv n' a), r' * r, mul_ne_zero hr' hr, fun s a => ?_⟩
    let x : WithConv (A' →ₐ[k] k) := WithConv.toConv ((Polynomial.aeval s).comp ψ)
    have hx : kPointsPullHom (k := k) f x = rootPt I hred hT hβ (r * s) := WithConv.ofConv_injective (AlgHom.ext fun a => by
      rw [← hd s a, ← Polynomial.coe_aeval_eq_eval]; rfl)
    have h1 : (n' * x * n'⁻¹).ofConv (f a) = (ψ (conjAlgEquiv n' (f a))).eval s := by
      rw [← ofConv_conjAlgEquiv_apply, ← Polynomial.coe_aeval_eq_eval]; rfl
    change (ψ (conjAlgEquiv n' (f a))).eval s = _
    rw [← h1, mul_assoc r', ← hconj, ← hx, ← hn', ← map_inv, ← map_mul, ← map_mul]
    rfl
  let p : rootSet I hT.isTorus → Prop := fun i => q i.1 i.2 ∧ q (-i.1) (neg_mem_rootSet I hred hT i.2)
  have key : ∀ i, b.IsPos i → p i := fun i hi => by
    refine hi.induction_on_reflect (p := p) (fun i hi => ?_) fun i j hi hj => ?_
    · have h1 : q i.1 i.2 := by
        obtain ⟨ψ, h0, h⟩ := hψ ⟨i, hi⟩
        exact ⟨ψ, h0, 1, one_ne_zero, fun s a => by rw [one_mul]; exact h s a⟩
      exact ⟨h1, hrefl ⟨i, hi⟩ i.2 _ (LatticeReflectionDatum.s_smul_self i.2) h1⟩
    · exact ⟨hrefl ⟨j, hj⟩ i.2 _ rfl hi.1, hrefl ⟨j, hj⟩ (neg_mem_rootSet I hred hT i.2) _ (by rw [smul_neg]; rfl) hi.2⟩
  have hall : ∀ α (hα : α ∈ rootSet I hT.isTorus), q α hα := fun α hα => by
    rcases isPos_or_neg (b := b) ⟨α, hα⟩ with h | h
    · exact (key _ h).1
    · obtain ⟨ψ, h0, r, hr, hd⟩ := (key _ h).2
      exact ⟨ψ, h0, r, hr, fun s a => by rw [hd s a, rootPt_congr_root I hred hT (neg_neg α) _ hα]⟩
  refine isCentralStep_of_lie hss hf hfin hI fun α hα D hD => ?_
  obtain ⟨ψ, h0, r, hr, hd⟩ := hall α hα
  have h1 : PointDerivation.map f (curveTangent ψ h0) = r • rootDer I hred hT hα := PointDerivation.ext fun a => by
    change (ψ (f a)).coeff 1 = r * rootDer I hred hT hα a
    have h2 : ψ (f a) = ((GaHopf.equivPoly k).symm (rootComorph I hred hT hα a)).comp (C r * X) := Polynomial.funext fun s => by
      rw [hd s a, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Polynomial.coe_aeval_eq_eval]; rfl
    rw [h2, Polynomial.comp_C_mul_X_coeff, pow_one, mul_comm, rootDer_apply]
    congr 1
    exact (one_mul _).symm
  have h2 := finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT α hα
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨_, rootDer_mem_pdWeightSpace I hred hT hα⟩ : pdWeightSpace I hT.isTorus α)
    (fun h => rootDer_ne_zero I hred hT hα (congrArg Subtype.val h))).1 h2 ⟨D, hD⟩
  refine ⟨(c * r⁻¹) • curveTangent ψ h0, ?_⟩
  rw [map_smul, h1, smul_smul, inv_mul_cancel_right₀ hr]
  exact congrArg Subtype.val hc

end Curves

/-- The matrix coefficients of right translations along a polynomial curve are polynomials. -/
theorem exists_polynomial_functional (g : A →ₗ[k] k) (w : A) (φ : A →ₐ[k] k[X]) :
    ∃ p : k[X], ∀ a, p.eval a = g (rightTransAlgHom (WithConv.toConv ((Polynomial.aeval a).comp φ)) w) := by
  have key : ∀ z : A ⊗[k] A, ∃ p : k[X], ∀ a, p.eval a = g (Algebra.TensorProduct.lift (AlgHom.id k A)
      ((Algebra.ofId k A).comp (WithConv.toConv ((Polynomial.aeval a).comp φ)).ofConv) (fun _ _ => Commute.all _ _) z) := fun z => by
    induction z with
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, fun a => by rw [Polynomial.eval_add, hp, hq, map_add, map_add]⟩
    | tmul x y =>
      refine ⟨C (g x) * φ y, fun a => ?_⟩
      rw [Algebra.TensorProduct.lift_tmul, mul_comm (AlgHom.id k A x)]
      change _ = g (algebraMap k A (Polynomial.aeval a (φ y)) * x)
      rw [← Algebra.smul_def, map_smul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_aeval_eq_eval, smul_eq_mul, mul_comm]
  exact key (Coalgebra.comul (R := k) w)

/-- An element of `K` whose `ℓ`-th power lies in `k` lies in `k`. -/
theorem exists_algebraMap_of_pow {K : Type*} [Field K] [Algebra k K] {ℓ : ℕ} (hℓ : 0 < ℓ) {h : K} {c : k} (hh : h ^ ℓ = algebraMap k K c) :
    ∃ c₀ : k, h = algebraMap k K c₀ ∧ c₀ ^ ℓ = c := by
  have h1 : _root_.IsIntegral k h := IsIntegral.of_pow hℓ (by rw [hh]; exact isIntegral_algebraMap)
  obtain ⟨c₀, hc₀⟩ := minpoly.mem_range_of_degree_eq_one k h (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h1))
  refine ⟨c₀, hc₀.symm, (algebraMap k K).injective ?_⟩
  rw [map_pow, ← hh, ← hc₀]

/-- The value of a restricted character. -/
theorem torusPtChar_res {A' : Type u} [CommRing A'] [HopfAlgebra k A'] {f : A →ₐc[k] A'} {I' : Ideal A'} [I'.IsHopfIdeal k] (hle : I ≤ I'.comap f)
    (x : WithConv (A' →ₐ[k] k)) (hx : ∀ a ∈ I', x.ofConv a = 0) (hx' : ∀ a ∈ I, (kPointsPullHom (k := k) f x).ofConv a = 0) (χ : CharLattice k I) :
    torusPtChar I' x hx (Multiplicative.ofAdd (charLatticeRes f I I' hle χ)) = torusPtChar I (kPointsPullHom (k := k) f x) hx' (Multiplicative.ofAdd χ) := by
  rw [torusPtChar_ofAdd, torusPtChar_ofAdd]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul χ).val
  change Ideal.Quotient.liftₐ _ x.ofConv hx (quotLiftBialgHom I _ _ (Additive.toMul χ).val) = _
  rw [← ha]
  rfl

section Step

variable {c : Cocharacter k (Spec[k] A)} {F : A} {ℓ n : ℕ}
  (e : Module.Basis (Fin n) k (kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ))

/-- The matrices of the elements of a polynomial curve which fixes `F` are polynomial. -/
theorem exists_matrix_curve (hF0 : algebraMap A (FractionRing A) F ≠ 0)
    (hw : ∀ v ∈ kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ, ∃ w : A, algebraMap A (FractionRing A) w = v * algebraMap A (FractionRing A) F)
    (x : k → WithConv (A →ₐ[k] k)) (φ : A →ₐ[k] k[X]) (hφ : ∀ a, (x a).ofConv = (Polynomial.aeval a).comp φ)
    (H : ∀ a, KummerCond (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ (x a) 1) :
    ∃ (M : k → Matrix.GeneralLinearGroup (Fin n) k) (γ : Matrix (Fin n) (Fin n) k[X]), (∀ a, IsMatrixOf e (x a) 1 (M a : Matrix (Fin n) (Fin n) k)) ∧
      ∀ a, (M a : Matrix (Fin n) (Fin n) k) = γ.map (Polynomial.eval a) := by
  choose M hM using fun a => (H a).exists_gl (e := e) (transR_mem_invField c)
  choose w hw using fun j => hw _ (e j).2
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hsum : ∀ v : Fin n → k, algebraMap A (FractionRing A) (∑ i, v i • w i) = (∑ i, v i • (e i : FractionRing A)) * algebraMap A (FractionRing A) F := fun v => by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hw, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_assoc]
  have hli : LinearIndependent k w := Fintype.linearIndependent_iff.2 fun v hv i => by
    have h1 := hsum v
    rw [hv, map_zero] at h1
    have h2 : ∑ i, v i • (e i : FractionRing A) = ∑ i, (0 : Fin n → k) i • (e i : FractionRing A) := by
      rw [(mul_eq_zero.1 h1.symm).resolve_right hF0]; simp
    exact congrFun (sum_injective h2) i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination k w)
    (LinearMap.ker_eq_bot'.2 fun v hv => funext (Fintype.linearIndependent_iff.1 hli v hv))
  choose p hp using fun i j => exists_polynomial_functional ((LinearMap.proj i).comp g) (w j) φ
  refine ⟨M, Matrix.of p, hM, fun a => Matrix.ext fun i j => ?_⟩
  have h1 : rightTransAlgHom (x a) (w j) = ∑ r, (M a : Matrix (Fin n) (Fin n) k) r j • w r := hinj (by
    rw [hsum fun r => (M a : Matrix (Fin n) (Fin n) k) r j, ← hM a j, ← transR_algebraMap, hw, map_mul, (H a).eq, one_pow, one_mul, one_mul])
  have h2 : WithConv.toConv ((Polynomial.aeval a).comp φ) = x a := WithConv.ofConv_injective (hφ a).symm
  rw [Matrix.map_apply, Matrix.of_apply, hp, h2, h1]
  exact (congrFun (LinearMap.congr_fun hg fun r => (M a : Matrix (Fin n) (Fin n) k) r j) i).symm

end Step

/-- `G(k)` is generated by the `x_α(a)` and the `n_α x_α(a) n_α⁻¹`. -/
theorem closure_x_conj_eq_top (hss : IsSemisimpleGroup I hred hT) (P : Pinning b) :
    Subgroup.closure {z | ∃ (i : b.support ⊕ b.support) (a : k), z = Sum.elim (fun i => P.x i a) (fun i => (P.n i).1 * P.x i a * (P.n i).1⁻¹) i} = ⊤ := by
  rw [eq_top_iff, ← P.gen_eq_top_of_isSemisimple hss, Pinning.gen, Subgroup.closure_le]
  rintro z (⟨i, a, rfl⟩ | ⟨i, a, rfl⟩)
  · exact Subgroup.subset_closure ⟨Sum.inl i, a, rfl⟩
  · obtain ⟨r, hr, h⟩ := exists_conj_rootPt_of_smul_eq I hred hT i.1.2 (neg_mem_rootSet I hred hT i.1.2) (P.n i) (by
      rw [← LatticeReflectionDatum.s_smul_self (D := weylRootDatum I hred hT) i.1.2, ← P.mk_eq i]; rfl)
    refine Subgroup.subset_closure ⟨Sum.inr i, r⁻¹ * (P.c i * a), ?_⟩
    refine Eq.trans ?_ (h _).symm
    rw [mul_inv_cancel_left₀ hr]; rfl

section Cover

variable {c : Cocharacter k (Spec[k] A)} {F : A} {ℓ n : ℕ}
  (e : Module.Basis (Fin n) k (kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ))

/-- The comorphism of the root homomorphism `x_α`. -/
noncomputable def xCurve (i : b.support) : A →ₐ[k] k[X] := ((GaHopf.equivPoly k).symm : GaHopf k →ₐ[k] k[X]).comp (rootComorph I hred hT i.1.2)

theorem ofConv_x (P : Pinning b) (i : b.support) (a : k) : (P.x i a).ofConv = (Polynomial.aeval a).comp (xCurve i) := rfl

theorem evalMatrix_conj (N : Matrix.GeneralLinearGroup (Fin n) k) (γ : Matrix (Fin n) (Fin n) k[X]) (M : Matrix.GeneralLinearGroup (Fin n) k) (a : k)
    (h : (M : Matrix (Fin n) (Fin n) k) = γ.map (Polynomial.eval a)) : ((N * M * N⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      ((N : Matrix (Fin n) (Fin n) k).map C * γ * ((N⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).map C).map (Polynomial.eval a) := by
  have h1 : ∀ L : Matrix (Fin n) (Fin n) k, (L.map C).map (Polynomial.evalRingHom a) = L := fun L => by ext r s; simp
  change _ = Matrix.map _ (Polynomial.evalRingHom a)
  rw [Matrix.map_mul, Matrix.map_mul, h1, h1, Units.val_mul, Units.val_mul, h]
  rfl

theorem pair_conj_mem {G H : Type*} [Group G] [Group H] {E : Subgroup (G × H)} {n x : G} {N M : H} (h1 : (n, N) ∈ E) (h2 : (x, M) ∈ E) :
    (n * x * n⁻¹, N * M * N⁻¹) ∈ E := E.mul_mem (E.mul_mem h1 h2) (E.inv_mem h1)

theorem conj_mul_split {G : Type*} [Group G] {n x y z : G} (h : x = y * z) : n * x * n⁻¹ = n * y * n⁻¹ * (n * z * n⁻¹) := by
  rw [h]; group

/-- The isogeny given by the pairs `(g, M)`. -/
theorem exists_cover_kummer (hss : IsSemisimpleGroup I hred hT) (P : Pinning b) (hℓ : 0 < ℓ) (hF0 : algebraMap A (FractionRing A) F ≠ 0)
    (hw : ∀ v ∈ kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ, ∃ w : A, algebraMap A (FractionRing A) w = v * algebraMap A (FractionRing A) F)
    (hx : ∀ i a, KummerCond (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ (P.x i a) 1)
    (hn : ∀ i, ∃ h, KummerCond (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ (P.n i).1 h) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : HopfAlgebra k A') (_ : Algebra.FiniteType k A') (_ : IsDomain A') (f : A →ₐc[k] A')
      (ρ : WithConv (A' →ₐ[k] k) →* Matrix.GeneralLinearGroup (Fin n) k), Function.Injective f ∧
      ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite ∧
      (∀ x, (kPointsPullHom (k := k) f x, ρ x) ∈ kummerGroup e (transR_mem_invField c)) ∧
      (∀ i j, ∃ m : A', ∀ x, x.ofConv m = (ρ x : Matrix (Fin n) (Fin n) k) i j) ∧
      ∀ i : b.support, ∃ ψ : A' →ₐ[k] k[X], (∀ a, (ψ a).coeff 0 = Coalgebra.counit (R := k) a) ∧ ∀ s a, (ψ (f a)).eval s = (P.x i s).ofConv a := by
  have hS := transR_mem_invField c
  choose M γ hM hγ using fun i => exists_matrix_curve e hF0 hw (P.x i) (xCurve i) (ofConv_x P i) (hx i)
  choose h hh using hn
  choose N hN using fun i => (hh i).exists_gl (e := e) hS
  have hMadd : ∀ i a a', M i (a + a') = M i a * M i a' := fun i a a' => Units.ext (by
    have h1 := (hM i a).mul (hM i a')
    rw [map_one, mul_one, ← P.x_add] at h1
    exact (hM i _).unique h1)
  have hxE : ∀ i a, (P.x i a, M i a) ∈ kummerGroup e hS := fun i a => ⟨1, hx i a, hM i a⟩
  have hnE : ∀ i, ((P.n i).1, N i) ∈ kummerGroup e hS := fun i => ⟨h i, hh i, hN i⟩
  obtain ⟨A', i1, i2, i3, i4, f, ρ, hf, hfin, hE, hcoef, hψ⟩ := exists_cover_of_lifts (kummerGroup e hS) (finite_ker_kummerGroup hS hF0 hℓ)
    (ι := b.support ⊕ b.support) (fun i a => Sum.elim (fun i => P.x i a) (fun i => (P.n i).1 * P.x i a * (P.n i).1⁻¹) i)
    (fun i a => Sum.elim (fun i => M i a) (fun i => N i * M i a * (N i)⁻¹) i)
    (by
      rintro (i | i) a
      · exact hxE i a
      · exact pair_conj_mem (hnE i) (hxE i a))
    (by
      rintro (i | i) a a'
      · exact P.x_add i a a'
      · exact conj_mul_split (P.x_add i a a'))
    (by
      rintro (i | i) a a'
      · exact hMadd i a a'
      · exact conj_mul_split (hMadd i a a'))
    (Sum.elim xCurve fun i => (xCurve i).comp (conjAlgEquiv (P.n i).1).toAlgHom)
    (by
      rintro (i | i) a
      · exact ofConv_x P i a
      · refine AlgHom.ext fun z => ?_
        exact (ofConv_conjAlgEquiv_apply (P.x i a) (P.n i).1 z).symm)
    (Sum.elim γ fun i => (N i : Matrix (Fin n) (Fin n) k).map C * γ i * ((N i)⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1.map C)
    (by
      rintro (i | i) a
      · exact hγ i a
      · exact evalMatrix_conj (N i) (γ i) (M i a) a (hγ i a))
    (closure_x_conj_eq_top hss P)
  refine ⟨A', i1, i2, i3, i4, f, ρ, hf, hfin, hE, hcoef, fun i => ?_⟩
  obtain ⟨ψ, h0, h1⟩ := hψ (Sum.inl i)
  refine ⟨ψ, h0, fun s a => ?_⟩
  rw [h1]; rfl

/-- The character `χ'` with `ℓ χ' = χ ∘ π`. -/
theorem exists_divided_character {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A'] {f : A →ₐc[k] A'}
    {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] (hT' : IsMaxTorusIdeal k A' I') (hle : I ≤ I'.comap f) {χ : CharLattice k I}
    (hF : HighestFunction I c F χ) (hℓ : 0 < ℓ) (ρ : WithConv (A' →ₐ[k] k) →* Matrix.GeneralLinearGroup (Fin n) k)
    (hE : ∀ x, (kPointsPullHom (k := k) f x, ρ x) ∈ kummerGroup e (transR_mem_invField c))
    (hcoef : ∀ i j, ∃ m : A', ∀ x, x.ofConv m = (ρ x : Matrix (Fin n) (Fin n) k) i j) : ∃ χ' : CharLattice k I', ℓ • χ' = charLatticeRes f I I' hle χ := by
  have hF0 := hF.map_ne_zero
  obtain ⟨v, hv⟩ : ∃ v : Fin n → k, ∑ i, v i • (e i : FractionRing A) = 1 := by
    refine ⟨e.repr ⟨1, one_mem_kummerSpan⟩, ?_⟩
    have h1 := congrArg Subtype.val (e.sum_repr ⟨1, one_mem_kummerSpan⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
  have hv0 : v ≠ 0 := fun h0 => by
    rw [h0] at hv
    simp at hv
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hdown : ∀ x : WithConv (A' →ₐ[k] k), (∀ a ∈ I', x.ofConv a = 0) → ∀ a ∈ I, (kPointsPullHom (k := k) f x).ofConv a = 0 := fun x hx a ha => hx _ (hle ha)
  have heig : ∀ (x : WithConv (A' →ₐ[k] k)) (hx : ∀ a ∈ I', x.ofConv a = 0), ∃ c₀ : k, (ρ x : Matrix (Fin n) (Fin n) k).mulVec v = c₀ • v ∧
      c₀ ^ ℓ = torusPtChar I _ (hdown x hx) (Multiplicative.ofAdd χ) := fun x hx => by
    obtain ⟨h, H, hMx⟩ := hE x
    have h1 : h ^ ℓ = algebraMap k (FractionRing A) (torusPtChar I _ (hdown x hx) (Multiplicative.ofAdd χ)) := by
      refine mul_right_cancel₀ hF0 (H.eq.symm.trans ?_)
      dsimp only
      rw [transR_algebraMap, IsScalarTower.algebraMap_apply k A (FractionRing A), ← map_mul, ← Algebra.smul_def]
      congr 1
      refine sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun g => ?_)
      rw [map_sub, ofConv_rightTrans, hF.right_torus _ (hdown x hx), map_smul, smul_eq_mul, sub_self]
    obtain ⟨c₀, h2, h3⟩ := exists_algebraMap_of_pow hℓ h1
    exact ⟨c₀, exists_eigenvalue v hv hMx h2, h3⟩
  choose mc hmc using fun s => hcoef j s
  let a₀ : A' := ∑ s, ((v j)⁻¹ * v s) • mc s
  have ha₀ : ∀ (x : WithConv (A' →ₐ[k] k)) (c₀ : k), (ρ x : Matrix (Fin n) (Fin n) k).mulVec v = c₀ • v → x.ofConv a₀ = c₀ := fun x c₀ h1 => by
    have h2 := congrFun h1 j
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [map_sum]
    simp only [map_smul, hmc, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, inv_mul_eq_iff_eq_mul₀ hj, mul_comm (v j), ← h2]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hlift : ∀ t : WithConv ((A' ⧸ I') →ₐ[k] k), ∀ a ∈ I', (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I') t).ofConv a = 0 :=
    fun t a ha => by
      change t.ofConv (Ideal.Quotient.mk I' a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  obtain ⟨ξ, hξ⟩ := exists_charLattice_of_multiplicative I' hT'.isTorus (Ideal.Quotient.mk I' a₀)
    (by
      refine ha₀ 1 1 ?_
      rw [map_one, one_smul]; exact Matrix.one_mulVec v)
    (fun t s => by
      obtain ⟨c₁, h1, -⟩ := heig _ (hlift t)
      obtain ⟨c₂, h2, -⟩ := heig _ (hlift s)
      have h3 : (t * s).ofConv (Ideal.Quotient.mk I' a₀) = c₁ * c₂ := by
        refine ha₀ (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I') (t * s)) _ ?_
        rw [map_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1, smul_smul, mul_comm]
      rw [h3]
      exact congrArg₂ _ (ha₀ _ _ h1).symm (ha₀ _ _ h2).symm)
  refine ⟨ξ, torusVal_injective hT'.isTorus (MonoidHom.ext fun t => ?_)⟩
  change torusPtChar I' t.1 (kills_torusPts t) (Multiplicative.ofAdd (ℓ • ξ)) = torusPtChar I' t.1 (kills_torusPts t) (Multiplicative.ofAdd _)
  obtain ⟨c₀, h1, h2⟩ := heig t.1 (kills_torusPts t)
  rw [torusPtChar_res hle _ _ (hdown _ (kills_torusPts t)), ← h2, ofAdd_nsmul, map_pow]
  congr 1
  rw [← ha₀ _ _ h1]
  exact (hξ (WithConv.toConv (Ideal.Quotient.liftₐ I' t.1.ofConv (kills_torusPts t)))).symm

end Cover

/-- **An isogeny which divides a dominant character.** -/
theorem exists_centralStep (hss : IsSemisimpleGroup I hred hT) {χ : CharLattice k I} (hχ : Dominant b χ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hdiv : ∀ i ∈ b.support, (ℓ : ℤ) ∣ (weylRootDatum I hred hT).coroot i.1 χ) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : HopfAlgebra k A') (_ : Algebra.FiniteType k A') (_ : IsDomain A') (hred' : IsReductive k (Spec[k] A'))
      (I' : Ideal A') (_ : I'.IsHopfIdeal k) (_ : IsDomain (A' ⧸ I')) (hT' : IsMaxTorusIdeal k A' I') (f : A →ₐc[k] A') (hle : I ≤ I'.comap f),
      IsCentralStep f I I' hred hred' hT hT' hle ∧ ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite ∧
        ∃ χ' : CharLattice k I', ℓ • χ' = charLatticeRes f I I' hle χ := by
  obtain ⟨P⟩ := Pinning.nonempty b
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨F, hF⟩ := exists_highestFunction hc hy hχ
  have hm : ∀ i : b.support, ∃ m : ℕ, (weylRootDatum I hred hT).coroot i.1.1 χ = (ℓ * m : ℕ) := fun i => by
    obtain ⟨m, hm⟩ := hdiv i.1 i.2
    have h1 := hχ i.1 i.2
    have h2 : 0 ≤ m := by
      by_contra hneg
      have : (ℓ : ℤ) * m < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hℓ) (not_le.1 hneg)
      omega
    exact ⟨m.toNat, by rw [hm]; push_cast; rw [Int.toNat_of_nonneg h2]⟩
  choose m hm using hm
  obtain ⟨hVfin, hw⟩ := finite_kummerSpan hc hy hF hℓ
  let e := Module.finBasis k (kummerSpan (transR k A) (invField c) (algebraMap A (FractionRing A) F) ℓ)
  obtain ⟨A', i1, i2, i3, i4, f, ρ, hf, hfin, hE, hcoef, hψ⟩ := exists_cover_kummer e hss P hℓ hF.map_ne_zero hw (kummerCond_x hc hy P hF ℓ)
    fun i => exists_kummerCond_n hc hy P hF hℓ i (hm i)
  have hred' := isReductive_of_finite_ker hred f hf hfin
  obtain ⟨I', hT', hI⟩ := exists_maxTorus_comap_eq hf hfin hred' hT
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  have hle : I ≤ I'.comap f := hI.ge
  exact ⟨A', i1, i2, i3, i4, hred', I', inferInstance, inferInstance, hT', f, hle, isCentralStep_of_curves hss P hf hfin hI hψ, hfin,
    exists_divided_character e hT' hle hF hℓ ρ hE hcoef⟩

end GroupScheme
end AlgebraicGeometry

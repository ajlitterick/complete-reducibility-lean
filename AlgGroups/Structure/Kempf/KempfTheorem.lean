/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.RationalRep

/-!
# Kempf's theorem for the adjoint representation

`G = Spec A` is connected reductive over `k = k̄` and `T = Spec (A ⧸ I)` is a maximal torus.

* `isRationalRep_Ad`: the adjoint representation on `Lie G` is rational.
* `leastWeight_Ad`: `leastWeight Ad γ v = minWeight γ v` for `v ≠ 0`.
* `kempfOptimal_of_form`: **Kempf's theorem** `KempfOptimal k A N` for a conjugation-invariant length `N` with `N(γ)² = b(γ, γ)` on `Y(T)`, where `b` is a
  positive definite integral form on `Y(T)` (G. R. Kempf, *Instability in invariant theory*, Ann. of Math. 108 (1978), Theorem 3.4, for the closed set `{0}`
  of the `G`-module `Lie G`). Invariance of `b` under the Weyl group follows from that of `N`.
* `kempfOptimal_weylLength`: `KempfOptimal k A (weylLength hT)`.

The proposition `KempfOptimal k A N` is not true for every conjugation-invariant length `N`: the values of `N` on the primitive cocharacters of a torus are then
arbitrary up to the Weyl group, so a maximum need not exist, and optimal cocharacters of `T` need not be proportional.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- The adjoint representation of `G(k)` on `Lie G`, as a `Representation`. -/
noncomputable def AdRep (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : Representation k (WithConv (A →ₐ[k] k)) (PointDerivation k A) where
  toFun g := (Ad g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
@[simp] lemma AdRep_apply (g : WithConv (A →ₐ[k] k)) (v : PointDerivation k A) : AdRep k A g v = Ad g v := rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma exists_leftTrans_eq (D : A →ₗ[k] k) (x : A) : ∃ a : A, ∀ g : WithConv (A →ₐ[k] k), D (leftTransAlgHom g x) = g.ofConv a := by
  let 𝓡 := Coalgebra.Repr.arbitrary k x
  refine ⟨∑ i ∈ 𝓡.index, D (𝓡.right i) • 𝓡.left i, fun g => ?_⟩
  have h : leftTransAlgHom g x = ∑ i ∈ 𝓡.index, g.ofConv (𝓡.left i) • 𝓡.right i := by
    change (leftTransAlgHom g).toLinearMap x = _
    rw [leftTransAlgHom_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, ← 𝓡.eq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma exists_Ad_eq (D : PointDerivation k A) (b : A) : ∃ a : A, ∀ g : WithConv (A →ₐ[k] k), Ad g D b = g.ofConv a := by
  let 𝓡 := Coalgebra.Repr.arbitrary k b
  choose a ha using fun i => exists_leftTrans_eq (k := k) (D : A →ₗ[k] k) (𝓡.left i)
  refine ⟨∑ i ∈ 𝓡.index, HopfAlgebra.antipode k (𝓡.right i) * a i, fun g => ?_⟩
  have h : rightTransAlgHom g⁻¹ b = ∑ i ∈ 𝓡.index, g.ofConv (HopfAlgebra.antipode k (𝓡.right i)) • 𝓡.left i := by
    change (rightTransAlgHom g⁻¹).toLinearMap b = _
    rw [rightTransAlgHom_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, ← 𝓡.eq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; rfl
  have h1 : ∀ x, D x = (D : A →ₗ[k] k) x := fun _ => rfl
  rw [Ad_apply, conjAlgEquiv_apply, h, h1, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ha, smul_eq_mul, map_mul]

omit [IsAlgClosed k] in
/-- The adjoint representation is rational. -/
theorem isRationalRep_Ad : IsRationalRep (AdRep k A) := by
  intro f v
  -- the evaluations at elements of `A` span the dual of `Lie G`
  let ev : A → Module.Dual k (PointDerivation k A) := fun b =>
    { toFun := fun D => D b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hspan : Submodule.span k (Set.range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span k (Set.range ev))]
    have : (Submodule.span k (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro D hD
      rw [Submodule.mem_dualCoannihilator] at hD
      rw [Submodule.mem_bot]
      ext b
      exact hD (ev b) (Submodule.subset_span ⟨b, rfl⟩)
    rw [this, Submodule.dualAnnihilator_bot]
  have hf : f ∈ Submodule.span k (Set.range ev) := hspan ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact exists_Ad_eq v b
  | zero => exact ⟨0, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun g => by rw [LinearMap.add_apply, ha, hb, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c • a, fun g => by rw [LinearMap.smul_apply, ha, map_smul]⟩

/-- For the adjoint representation `leastWeight` is `minWeight`. -/
theorem leastWeight_Ad [IsDomain A] (γ : Cocharacter k (Spec[k] A)) {v : PointDerivation k A} (hv : v ≠ 0) :
    leastWeight (AdRep k A) γ v = minWeight γ v := by
  classical
  have key : {n | WeightGE (AdRep k A) γ n v} = Set.Iic (minWeight γ v) := by
    ext n
    rw [Set.mem_Iic]
    have hw : ∀ (i : ℤ) (t : kˣ), Ad (cocharEval (k := k) γ t) (pdWeightProj γ i v) = (t : k) ^ i • pdWeightProj γ i v := fun i t =>
      Ad_cocharEval_of_mem_dynWeightSpace γ ⟨v, rfl⟩ t
    constructor
    · intro h
      obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (PointDerivation k A), f (pdWeightProj γ (minWeight γ v) v) ≠ 0 := by
        by_contra! h0
        exact pdWeightProj_minWeight_ne_zero γ hv ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
      obtain ⟨q, hq⟩ := h (f ∘ₗ pdWeightProj γ (minWeight γ v))
      refine le_of_forall_mul_zpow_eq hf (q := q) fun t => ?_
      rw [← hq t, LinearMap.comp_apply, AdRep_apply, pdWeightProj_Ad (cocharEval_mem_leviSubgroup γ t), hw, map_smul, smul_eq_mul, mul_comm]
    · intro hn f
      obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) γ
      have hsum : ∑ i ∈ S, pdWeightProj γ i v = v := by
        rw [← sub_eq_zero]
        refine eq_zero_of_forall_pdWeightProj_eq_zero γ fun j => ?_
        rw [map_sub, map_sum]
        simp only [pdWeightProj_comp]
        by_cases hj : j ∈ S
        · rw [Finset.sum_ite_eq, ite_eq_left hj, sub_self]
        · rw [Finset.sum_ite_eq, ite_eq_right hj, hS v j hj, sub_self]
      refine ⟨∑ i ∈ S, Polynomial.C (f (pdWeightProj γ i v)) * Polynomial.X ^ (i - n).toNat, fun t => ?_⟩
      conv_lhs => rw [AdRep_apply, ← hsum, map_sum, map_sum]
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw, map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      by_cases h0 : pdWeightProj γ i v = 0
      · rw [h0, map_zero]; ring
      · have h1 := minWeight_le γ h0
        have h2 : (t : k) ^ i = (t : k) ^ n * (t : k) ^ (i - n).toNat := by
          rw [← zpow_natCast, ← zpow_add₀ t.ne_zero]
          congr 1; omega
        rw [h2]; ring
  rw [leastWeight, key, csSup_Iic]

variable [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- For `v ≠ 0` in `Lie G` the function `γ ↦ minWeight γ v` is a state function. -/
theorem isStateFunction_minWeight (hT : IsTorus k (Spec[k] (A ⧸ I))) {v : PointDerivation k A} (hv : v ≠ 0) :
    IsStateFunction I fun γ => minWeight γ v := by
  have h := isStateFunction_leastWeight I hT (isRationalRep_Ad (k := k) (A := A)) hv
  rwa [show (fun γ => leastWeight (AdRep k A) γ v) = fun γ => minWeight γ v from funext fun γ => leastWeight_Ad γ hv] at h

/-- **Kempf's theorem** for the adjoint representation (Kempf 1978, Theorem 3.4). Let `G = Spec A` be connected reductive, `T = Spec (A ⧸ I)` a maximal
torus, `b` a positive definite integral form on `Y(T)` and `N` a conjugation-invariant length on the cocharacters of `G` with `N(γ)² = b(γ, γ)` for
`γ ∈ Y(T)`. Then `KempfOptimal k A N`. -/
theorem kempfOptimal_of_form (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    {b : LinearMap.BilinForm ℤ (CocharLattice k I)} (hbs : ∀ y z, b y z = b z y) (hb : ∀ y, y ≠ 0 → 0 < b y y)
    {N : Cocharacter k (Spec[k] A) → ℝ} (hN : IsConjInvariantLength k A N)
    (hNb : ∀ (γ : Cocharacter k (Spec[k] A)) (hg : CocharFactorsThrough I γ),
      N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ)) : KempfOptimal k A N := by
  intro v hv hpos
  have hm := isStateFunction_minWeight hT.isTorus hv
  refine ⟨hm.exists_isOptimalFor hT hbs hb hN hNb hpos, fun γ γ' ho ho' => ?_, fun γ ho p hp => ?_⟩
  · have hP := (hm.parSubgroup_eq_of_isOptimalFor hred hT hb hN hNb hpos ho ho').1
    have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A γ) := isDomain_dynamicParabolic γ
    have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A γ') := isDomain_dynamicParabolic γ'
    refine le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_) (le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_)
    · rw [killsIdeal_parabolic_iff] at hg ⊢; rwa [hP]
    · rw [killsIdeal_parabolic_iff] at hg ⊢; rwa [← hP]
  · obtain ⟨q, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective p
    exact hm.isOptimalFor_cocharConj hN ho ((killsIdeal_parabolic_iff k q).1 ((killsIdeal_parabolic_iff_mem γ q).2 hp))

/-- An integral bilinear form with `b(y, y) = weylNormSq y`. -/
theorem exists_bilinForm_weylNormSq (hT : IsMaxTorusIdeal k A I) :
    ∃ b : LinearMap.BilinForm ℤ (CocharLattice k I), (∀ y z, b y z = b z y) ∧ ∀ y, b y y = weylNormSq hT y := by
  let _ := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  refine ⟨LinearMap.mk₂ ℤ (fun y z => 2 * ∑ w : WeylGroup k I, ∑ x ∈ charGens hT, (w • y) x * (w • z) x) (fun y y' z => ?_) (fun c y z => ?_)
    (fun y z z' => ?_) (fun c y z => ?_), fun y z => ?_, fun y => ?_⟩
  · simp only [smul_add, AddMonoidHom.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  · simp only [weylGroup_smul_cocharLattice_apply, AddMonoidHom.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [smul_add, AddMonoidHom.add_apply, Finset.sum_add_distrib, mul_add]
  · simp only [weylGroup_smul_cocharLattice_apply, AddMonoidHom.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [LinearMap.mk₂_apply, mul_comm]
  · simp only [LinearMap.mk₂_apply, weylNormSq, sqForm, pow_two]

/-- **Kempf's theorem for the Weyl length.** -/
theorem kempfOptimal_weylLength (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) :
    KempfOptimal k A (weylLength hT) := by
  obtain ⟨b, hbs, hb⟩ := exists_bilinForm_weylNormSq hT
  refine kempfOptimal_of_form hred hT hbs (fun y hy => ?_) (isConjInvariantLength_weylLength hT) fun γ hγ => ?_
  · rw [hb]; exact weylNormSq_pos hT hy
  · rw [hb, weylLength_sq hT γ hγ]

end GroupScheme
end AlgebraicGeometry

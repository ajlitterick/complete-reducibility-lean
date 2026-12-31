import ReductiveReps.HighestWeight.LieAction
import ReductiveReps.LowHeight.PowerCurve

/-! # Weights of a tangent vector

An infinitesimal action can shift a weight only by a root or by zero.
Consequently a matrix coefficient from μ to μ + nα for n ≥ 2
has vanishing linear term on every curve through the identity.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic WithConv
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation "C" => WithConv (A →ₐ[k] Polynomial k)

noncomputable def tangent (ψ : WithConv (A →ₐ[k] Polynomial k)) (h : pointAt ψ 0 = 1) :
    PointDerivation k A where
  toLinearMap := (Polynomial.lcoeff k 1).comp ψ.ofConv.toLinearMap
  leibniz a b := by
    have he (x : A) : (ψ.ofConv x).coeff 0 = Coalgebra.counit (R := k) x := by
      rw [Polynomial.coeff_zero_eq_eval_zero,← pointAt_apply,h]
      rfl
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Polynomial.lcoeff_apply,map_mul,
      Polynomial.mul_coeff_one,he]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "H" => serreHeight I hr hT b

omit [IsDomain (A ⧸ I)] in
theorem lie_shift (hρ : IsRational ρ) {μ ν : X} {v : W} (hv : v ∈ wt I ρ μ)
    {z : PointDerivation k A} (hz : z ∈ pdWeightSpace I hT.isTorus ν) :
    hρ.lie z v ∈ wt I ρ (μ+ν) := by
  intro t ht
  have he : ρ t * hρ.lie z = hρ.lie (Ad t z) * ρ t := by
    rw [hρ.lie_Ad,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  rw [← mul_apply_eq_comp,he,mul_apply_eq_comp,hv t ht,
    Ad_of_mem_pdWeightSpace I hT.isTorus t ht hz,map_smul,map_smul,LinearMap.smul_apply,
    smul_smul,ofAdd_add,map_mul]

theorem no_multiple (b : (reductiveRootDatum I hr hT).Base)
    {i : Φ} (hi : b.IsPos i) {n : ℕ} (hn : 2 ≤ n) :
    n • i.1 ≠ (0 : X) ∧ n • i.1 ∉ rootSet I hT.isTorus := by
  have h := height_pos_root hi
  have hd : serreHeight I hr hT b i.1 < serreHeight I hr hT b (n • i.1) := by
    rw [height_nsmul]
    exact lt_mul_of_one_lt_left (by omega) (by omega)
  constructor
  · intro e
    rw [e,serreHeight_zero] at hd
    omega
  · intro hr'
    rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hr hT i.2 hr'
      (by decide : (1 : ℤ) ≠ 0) (n := n) (by rw [one_smul,natCast_zsmul]) with he | he
    · rw [he] at hd; exact hd.false
    · rw [he,height_neg] at hd; omega

theorem tangent_shift_zero (hρ : IsRational ρ) {μ : X} {v : W} (hv : v ∈ wt I ρ μ)
    {i : Φ} (hi : b.IsPos i) {n : ℕ} (hn : 2 ≤ n) (ℓ : Module.Dual k W)
    (hℓ : ∀ ν ≠ μ + n • i.1, ∀ w ∈ wt I ρ ν, ℓ w = 0) (z : PointDerivation k A) :
    ℓ (hρ.lie z v) = 0 := by
  obtain ⟨S,hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
  rw [← torusWeightProj_sum I hT.isTorus hS z,map_sum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  have hm := torusWeightProj_mem_pdWeightSpace I hT.isTorus ν z
  by_cases hz : torusWeightProj I hT.isTorus ν z = 0
  · rw [hz,map_zero,LinearMap.zero_apply,map_zero]
  refine hℓ _ ?_ _ (lie_shift (hT := hT) hρ hv hm)
  intro he
  have hν := add_left_cancel he
  obtain ⟨h₁,h₂⟩ := no_multiple b hi hn
  exact h₂ (hν ▸ (show ν ∈ rootSet I hT.isTorus from
    ⟨hν.symm ▸ h₁,fun e => hz (by rwa [e,Submodule.mem_bot] at hm)⟩))

theorem coeff_one_zero (hρ : IsRational ρ) {μ : X} {v : W} (hv : v ∈ wt I ρ μ)
    {i : Φ} (hi : b.IsPos i) {n : ℕ} (hn : 2 ≤ n) (ℓ : Module.Dual k W)
    (hℓ : ∀ ν ≠ μ + n • i.1, ∀ w ∈ wt I ρ ν, ℓ w = 0)
    (ψ : C) (h : pointAt ψ 0 = 1) :
    (ψ.ofConv (hρ.mcoeff ℓ v)).coeff 1 = 0 := by
  have h0 := tangent_shift_zero hρ hv hi hn ℓ hℓ (tangent ψ h)
  rw [IsRational.lie_apply,hρ.dual_act] at h0
  exact h0

end AlgebraicGeometry.GroupScheme.LowHeight

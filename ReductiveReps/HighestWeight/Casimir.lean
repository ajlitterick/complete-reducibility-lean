/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Lie.FormComplement
import ReductiveReps.HighestWeight.LieAction
import ReductiveReps.HighestWeight.Linked

/-!
# The Casimir operator of an invariant form, and linked weights

Let `G = Spec A` be connected reductive over an algebraically closed field `k`, with maximal torus `T = Spec (A ⧸ I)` and a base `b` of its roots. Let `B` be
a nondegenerate symmetric `Ad(G(k))`-invariant form on `Lie(G)` (`IsInvLieForm B`), for instance the trace form of a rational module (`isInvForm_traceForm`).

* `IsRational.casimir hρ hB`: the operator `Ω = ∑ x_i x^i` on a rational module, for dual bases `x_i`, `x^i` of `Lie(G)`. It commutes with `G(k)`
  (`casimir_comm`) and is natural (`casimir_natural`).
* `charForm hB μ ν = (μ|ν)`: the form on the differentials of the characters of `T` which is dual to the restriction of `B` to `Lie(T)`.
* `IsRational.casimir_apply`: on a vector `v` of weight `lam` killed by the positive root spaces, `Ω v = ((lam|lam) + (lam|2ρ)) v`.
* `Linked.casimirScalar_eq`: if `Linked b mu lam` then `(mu|mu) + (mu|2ρ) = (lam|lam) + (lam|2ρ)` in `k`.
* `charForm_root_mul`: `(α|ν) B(h_α, h_α) = 2 ⟨ν, α^∨⟩` for a root `α`, where `h_α = dα^∨(1)`; for the trace form of a module `V`,
  `B(h_α, h_α) = ∑_ν dim(V_ν) ⟨ν, α^∨⟩²` (`wtGram`).
* `Linked.dvd_sum`: the integral version. Let `p ≠ 2`, and let `q_α` be integers with `q_α ∑_ν dim(V_ν) ⟨ν, α^∨⟩² = N` for all simple `α`, where `p ∤ N`. If
  `Linked b mu lam` and `lam - mu = ∑ n_α α` then `p ∣ ∑ n_α q_α (⟨lam + mu, α^∨⟩ + 2)`.
* `Linked.dvd_of_form`: the same in terms of a `ℚ`-valued form `F` on `X(T)`: `p` divides `M (C(lam) - C(mu))` with `C(lam) = F(lam, lam + 2ρ) / 2`.
* `nondegenerate_of_gram`: the trace form of `V` is nondegenerate if its Gram determinant on `rank(T)` cocharacters is nonzero in `k`, and `B(h_α, h_α) ≠ 0`
  in `k` for the simple roots `α`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Contraction with a nondegenerate form -/

section Contract

variable {k L M : Type*} [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L] [AddCommGroup M] [Module k M] {B : LinearMap.BilinForm k L}

/-- `∑ f(x_i, x^i)` for dual bases `x_i`, `x^i` with respect to `B`. -/
noncomputable def contract (hB : B.Nondegenerate) (f : L →ₗ[k] L →ₗ[k] M) : M :=
  ∑ i, f (Module.finBasis k L i) (B.dualBasis hB (Module.finBasis k L) i)

/-- The contraction can be computed with any two families such that `z = ∑ B(y_i, z) x_i` for all `z`. -/
theorem contract_eq (hB : B.Nondegenerate) (f : L →ₗ[k] L →ₗ[k] M) {ι : Type*} [Fintype ι] {x y : ι → L} (h : ∀ z, z = ∑ i, B (y i) z • x i) :
    contract hB f = ∑ i, f (x i) (y i) := by
  have h1 : ∀ i, y i = ∑ j, B (y i) (Module.finBasis k L j) • B.dualBasis hB (Module.finBasis k L) j := fun i => by
    conv_lhs => rw [← (B.dualBasis hB (Module.finBasis k L)).sum_repr (y i)]
    simp only [LinearMap.BilinForm.dualBasis_repr_apply]
  have h2 : ∀ i, f (x i) (y i) = ∑ j, B (y i) (Module.finBasis k L j) • f (x i) (B.dualBasis hB (Module.finBasis k L) j) := fun i => by
    conv_lhs => rw [h1 i, map_sum]
    simp only [map_smul]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [h (Module.finBasis k L j), map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]

theorem eq_sum_dualBasis (hB : B.Nondegenerate) (z : L) : z = ∑ i, B (B.dualBasis hB (Module.finBasis k L) i) z • Module.finBasis k L i := by
  conv_lhs => rw [← (Module.finBasis k L).sum_repr z]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_rhs => rw [← (Module.finBasis k L).sum_repr z, map_sum]
  simp [LinearMap.BilinForm.apply_dualBasis_left]

/-- The form on the dual space which is dual to `B`. -/
noncomputable def dualForm (hB : B.Nondegenerate) (φ ψ : Module.Dual k L) : k := contract hB ((LinearMap.mul k k).compl₁₂ φ ψ)

theorem dualForm_eq (hB : B.Nondegenerate) (hs : B.IsSymm) (φ : Module.Dual k L) {ψ : Module.Dual k L} {t : L} (h : ∀ y, ψ y = B t y) :
    dualForm hB φ ψ = φ t := by
  have h1 := congrArg φ (eq_sum_dualBasis hB t)
  rw [map_sum] at h1
  rw [h1, dualForm, contract]
  refine Finset.sum_congr rfl fun i _ => ?_
  change φ (Module.finBasis k L i) * ψ (B.dualBasis hB (Module.finBasis k L) i) = _
  rw [h, map_smul, smul_eq_mul, mul_comm, hs.eq]

omit [FiniteDimensional k L] in
theorem nondegenerate_iff_of_symm (hs : B.IsSymm) : B.Nondegenerate ↔ ∀ x, (∀ y, B x y = 0) → x = 0 := hs.isRefl.nondegenerate_iff_separatingLeft

theorem exists_dual_eq (hB : B.Nondegenerate) (ψ : Module.Dual k L) : ∃ t, ∀ y, ψ y = B t y :=
  ⟨(B.toDual hB).symm ψ, fun y => (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) ψ y).symm⟩

theorem dualForm_comm (hB : B.Nondegenerate) (hs : B.IsSymm) (φ ψ : Module.Dual k L) : dualForm hB φ ψ = dualForm hB ψ φ := by
  obtain ⟨s, h1⟩ := exists_dual_eq hB φ
  obtain ⟨t, h2⟩ := exists_dual_eq hB ψ
  rw [dualForm_eq hB hs φ h2, dualForm_eq hB hs ψ h1, h1, h2, hs.eq]

theorem dualForm_add_left (hB : B.Nondegenerate) (hs : B.IsSymm) (φ φ' ψ : Module.Dual k L) :
    dualForm hB (φ + φ') ψ = dualForm hB φ ψ + dualForm hB φ' ψ := by
  obtain ⟨t, h⟩ := exists_dual_eq hB ψ
  rw [dualForm_eq hB hs _ h, dualForm_eq hB hs _ h, dualForm_eq hB hs _ h]; rfl

end Contract

/-! ### Invariant forms and the Casimir operator -/

section Casimir

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- A nondegenerate symmetric `Ad(G(k))`-invariant form on `Lie(G)`. -/
structure IsInvLieForm (B : LinearMap.BilinForm k (PointDerivation k A)) : Prop where
  nondeg : B.Nondegenerate
  symm : B.IsSymm
  inv : ∀ (g : WithConv (A →ₐ[k] k)) (x y : PointDerivation k A), B (Ad g x) (Ad g y) = B x y

variable {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}

namespace IsRational

/-- The trace form of a rational module on `Lie(G)`. -/
noncomputable def traceForm (hρ : IsRational ρ) : LinearMap.BilinForm k (PointDerivation k A) :=
  ((LinearMap.mul k (Module.End k V)).compr₂ (LinearMap.trace k V)).compl₁₂ hρ.lie hρ.lie

theorem traceForm_apply (hρ : IsRational ρ) (x y : PointDerivation k A) : hρ.traceForm x y = LinearMap.trace k V (hρ.lie x * hρ.lie y) := rfl

theorem traceForm_Ad (hρ : IsRational ρ) (g : WithConv (A →ₐ[k] k)) (x y : PointDerivation k A) : hρ.traceForm (Ad g x) (Ad g y) = hρ.traceForm x y := by
  have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h1 : hρ.lie (Ad g x) * hρ.lie (Ad g y) = ρ g * (hρ.lie x * hρ.lie y * ρ g⁻¹) := by
    rw [lie_Ad, lie_Ad]
    calc ρ g * hρ.lie x * ρ g⁻¹ * (ρ g * hρ.lie y * ρ g⁻¹) = ρ g * hρ.lie x * (ρ g⁻¹ * ρ g) * hρ.lie y * ρ g⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [h, mul_one]; simp only [mul_assoc]
  rw [traceForm_apply, h1, LinearMap.trace_mul_comm, mul_assoc, h, mul_one, traceForm_apply]

theorem traceForm_isSymm (hρ : IsRational ρ) : hρ.traceForm.IsSymm := ⟨fun _ _ => LinearMap.trace_mul_comm k _ _⟩

theorem isInvForm_traceForm (hρ : IsRational ρ) (h : hρ.traceForm.Nondegenerate) : IsInvLieForm hρ.traceForm := ⟨h, hρ.traceForm_isSymm, hρ.traceForm_Ad⟩

variable {B : LinearMap.BilinForm k (PointDerivation k A)}

/-- The Casimir operator `∑ x_i x^i`. -/
noncomputable def casimir (hρ : IsRational ρ) (hB : IsInvLieForm B) : Module.End k V :=
  contract hB.nondeg ((LinearMap.mul k (Module.End k V)).compl₁₂ hρ.lie hρ.lie)

theorem casimir_eq (hρ : IsRational ρ) (hB : IsInvLieForm B) {ι : Type*} [Fintype ι] {x y : ι → PointDerivation k A} (h : ∀ z, z = ∑ i, B (y i) z • x i) :
    hρ.casimir hB = ∑ i, hρ.lie (x i) * hρ.lie (y i) := contract_eq _ _ h

/-- The Casimir operator commutes with `G(k)`. -/
theorem casimir_comm (hρ : IsRational ρ) (hB : IsInvLieForm B) (g : WithConv (A →ₐ[k] k)) : ρ g * hρ.casimir hB = hρ.casimir hB * ρ g := by
  have h1 : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hz : ∀ z : PointDerivation k A, Ad g (Ad g⁻¹ z) = z := fun z => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  have h2 := hρ.casimir_eq hB (x := fun i => Ad g (Module.finBasis k _ i)) (y := fun i => Ad g (B.dualBasis hB.nondeg (Module.finBasis k _) i)) fun z => by
    conv_lhs => rw [← hz z, eq_sum_dualBasis hB.nondeg (Ad g⁻¹ z), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    conv_rhs => rw [← hz z, hB.inv]
  conv_rhs => rw [h2, Finset.sum_mul]
  rw [casimir, contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_Ad, lie_Ad, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  simp only [mul_assoc]
  rw [h1, mul_one, ← mul_assoc (ρ g⁻¹), h1, one_mul]

/-- The Casimir operator is natural. -/
theorem casimir_natural (hρ : IsRational ρ) (hσ : IsRational σ) (hB : IsInvLieForm B) (φ : V →ₗ[k] W) (hφ : ∀ g v, φ (ρ g v) = σ g (φ v)) (v : V) :
    φ (hρ.casimir hB v) = hσ.casimir hB (φ v) := by
  simp only [casimir, contract, LinearMap.sum_apply, map_sum, LinearMap.compl₁₂_apply, LinearMap.mul_apply', mul_apply_eq_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [hρ.lie_natural hσ φ hφ, hρ.lie_natural hσ φ hφ]

theorem casimir_eq_smul_of_injective (hρ : IsRational ρ) (hσ : IsRational σ) (hB : IsInvLieForm B) (φ : V →ₗ[k] W) (hφ : ∀ g v, φ (ρ g v) = σ g (φ v))
    (hi : Function.Injective φ) {c : k} (h : ∀ w, hσ.casimir hB w = c • w) (v : V) : hρ.casimir hB v = c • v :=
  hi (by rw [hρ.casimir_natural hσ hB φ hφ, h, map_smul])

theorem casimir_eq_smul_of_surjective (hρ : IsRational ρ) (hσ : IsRational σ) (hB : IsInvLieForm B) (φ : V →ₗ[k] W) (hφ : ∀ g v, φ (ρ g v) = σ g (φ v))
    (hs : Function.Surjective φ) {c : k} (h : ∀ v, hρ.casimir hB v = c • v) (w : W) : hσ.casimir hB w = c • w := by
  obtain ⟨v, rfl⟩ := hs w
  rw [← hρ.casimir_natural hσ hB φ hφ, h, map_smul]

/-- If a generator is an eigenvector of the Casimir operator then the operator is a scalar. -/
theorem casimir_eq_smul_of_gen (hρ : IsRational ρ) (hB : IsInvLieForm B) {v : V} (hgen : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → v ∈ N → N = ⊤)
    {c : k} (h : hρ.casimir hB v = c • v) (w : V) : hρ.casimir hB w = c • w := by
  have hN : ∀ w, w ∈ LinearMap.ker (hρ.casimir hB - c • 1) ↔ hρ.casimir hB w = c • w := fun w => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have h1 := hgen (LinearMap.ker (hρ.casimir hB - c • 1)) (fun g w hw => (hN _).2 (by
    rw [← mul_apply_eq_comp, ← hρ.casimir_comm hB g, mul_apply_eq_comp, (hN w).1 hw, map_smul])) ((hN v).2 h)
  exact (hN w).1 (h1 ▸ Submodule.mem_top)

end IsRational

end Casimir

/-! ### The restriction to the torus and the root spaces -/

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {B : LinearMap.BilinForm k (PointDerivation k A)}

variable (hred hT) in
include hred in
/-- A property of elements of `Lie(G)` which is additive and holds on `Lie(T)` and on the root spaces holds everywhere. -/
theorem lie_induction {P : PointDerivation k A → Prop} (hadd : ∀ x y, P x → P y → P (x + y)) (h0 : ∀ x ∈ pointDerivationKill (k := k) I, P x)
    (hr : ∀ α ∈ rootSet I hT.isTorus, ∀ x ∈ pdWeightSpace I hT.isTorus α, P x) (z : PointDerivation k A) : P z := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
  rw [← torusWeightProj_sum I hT.isTorus hS z]
  have hz : P 0 := h0 0 (zero_mem _)
  refine Finset.sum_induction _ P hadd hz fun β _ => ?_
  have hm : torusWeightProj I hT.isTorus β z ∈ pdWeightSpace I hT.isTorus β := ⟨z, rfl⟩
  by_cases h1 : β = 0
  · subst h1
    rw [pdWeightSpace_zero_of_isReductive I hred hT] at hm
    exact h0 _ hm
  · by_cases h2 : pdWeightSpace I hT.isTorus β = ⊥
    · rw [h2, Submodule.mem_bot] at hm; rw [hm]; exact hz
    · exact hr β ⟨h1, h2⟩ _ hm

variable (hred hT) in
include hred hT in
/-- An invariant form is nondegenerate on `Lie(T)`. -/
theorem IsInvLieForm.restrict_nondegenerate (hB : IsInvLieForm B) : (B.restrict (pointDerivationKill (k := k) I)).Nondegenerate := by
  have hs : (B.restrict (pointDerivationKill (k := k) I)).IsSymm := ⟨fun x y => hB.symm.eq x y⟩
  refine (nondegenerate_iff_of_symm hs).2 fun x hx => ?_
  refine Subtype.ext (((nondegenerate_iff_of_symm hB.symm).1 hB.nondeg) x.1 fun z => ?_)
  refine lie_induction hred hT (P := fun z => B x.1 z = 0) (fun y z hy hz => by rw [map_add, hy, hz, add_zero]) (fun y hy => hx ⟨y, hy⟩) (fun α hα y hy => ?_) z
  refine bilin_eq_zero_of_mem_pdWeightSpace I hT.isTorus B hB.inv (α := 0) (β := α) (by rw [zero_add]; exact hα.1) ?_ hy
  rw [pdWeightSpace_zero_of_isReductive I hred hT]; exact x.2

variable (I) in
/-- The differential of a character on `Lie(T)`. -/
noncomputable def dcharT (μ : CharLattice k I) : Module.Dual k (pointDerivationKill (k := k) I) := dchar I μ ∘ₗ (pointDerivationKill (k := k) I).subtype

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem dcharT_apply (μ : CharLattice k I) (x : pointDerivationKill (k := k) I) : dcharT I μ x = dchar I μ x.1 := rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem dcharT_add (μ ν : CharLattice k I) : dcharT I (μ + ν) = dcharT I μ + dcharT I ν := LinearMap.ext fun x => dchar_add x.2 μ ν

variable (hred hT) in
/-- The form `(μ|ν)` on characters of `T`, with values in `k`, which is dual to the restriction of `B` to `Lie(T)`. -/
noncomputable def charForm (hB : IsInvLieForm B) : CharLattice k I →+ CharLattice k I →+ k :=
  have hs : (B.restrict (pointDerivationKill (k := k) I)).IsSymm := ⟨fun x y => hB.symm.eq x y⟩
  AddMonoidHom.mk' (fun μ => AddMonoidHom.mk' (fun ν => dualForm (hB.restrict_nondegenerate hred hT) (dcharT I μ) (dcharT I ν)) fun ν ν' => by
    rw [dcharT_add, dualForm_comm _ hs, dualForm_add_left _ hs, dualForm_comm _ hs, dualForm_comm _ hs (dcharT I ν')])
    fun μ μ' => AddMonoidHom.ext fun ν => by
      change dualForm _ (dcharT I (μ + μ')) _ = dualForm _ (dcharT I μ) _ + dualForm _ (dcharT I μ') _
      rw [dcharT_add, dualForm_add_left _ hs]

theorem charForm_apply (hB : IsInvLieForm B) (μ ν : CharLattice k I) :
    charForm hred hT hB μ ν = dualForm (hB.restrict_nondegenerate hred hT) (dcharT I μ) (dcharT I ν) := rfl

theorem charForm_comm (hB : IsInvLieForm B) (μ ν : CharLattice k I) : charForm hred hT hB μ ν = charForm hred hT hB ν μ :=
  dualForm_comm (hB.restrict_nondegenerate hred hT) ⟨fun x y => hB.symm.eq x y⟩ _ _

/-- If `t ∈ Lie(T)` represents the differential of `ν` then `(μ|ν) = dμ(t)`. -/
theorem charForm_eq (hB : IsInvLieForm B) (μ : CharLattice k I) {ν : CharLattice k I} {t : PointDerivation k A} (ht : t ∈ pointDerivationKill (k := k) I)
    (h : ∀ y ∈ pointDerivationKill (k := k) I, dchar I ν y = B t y) : charForm hred hT hB μ ν = dchar I μ t :=
  dualForm_eq (hB.restrict_nondegenerate hred hT) ⟨fun x y => hB.symm.eq x y⟩ (dcharT I μ) (ψ := dcharT I ν) (t := ⟨t, ht⟩) fun y => h y.1 y.2

omit [IsDomain (A ⧸ I)] in
/-- Root vectors dual to the root vectors `rootDer`. -/
theorem IsInvLieForm.exists_dual_root (hB : IsInvLieForm B) (α : rootSet I hT.isTorus) :
    ∃ f ∈ pdWeightSpace I hT.isTorus (-α.1), B f (rootDer I hred hT α.2) = 1 := by
  obtain ⟨z, hz⟩ : ∃ z, B (rootDer I hred hT α.2) z ≠ 0 := by
    by_contra h
    push Not at h
    exact rootDer_ne_zero I hred hT α.2 (((nondegenerate_iff_of_symm hB.symm).1 hB.nondeg) _ h)
  have h1 : B z (rootDer I hred hT α.2) = B (torusWeightProj I hT.isTorus (-α.1) z) (rootDer I hred hT α.2) :=
    bilin_eq_bilin_torusWeightProj I hT.isTorus B hB.inv (-α.1) z (by rw [neg_neg]; exact rootDer_mem_pdWeightSpace I hred hT α.2)
  rw [hB.symm.eq] at hz
  refine ⟨(B z (rootDer I hred hT α.2))⁻¹ • torusWeightProj I hT.isTorus (-α.1) z, Submodule.smul_mem _ _ ⟨z, rfl⟩, ?_⟩
  rw [map_smul, LinearMap.smul_apply, ← h1, smul_eq_mul, inv_mul_cancel₀ hz]

/-- The bracket of dual root vectors represents the differential of the root. -/
theorem IsInvLieForm.bracket_root (hB : IsInvLieForm B) (α : rootSet I hT.isTorus) {f : PointDerivation k A} (hf : f ∈ pdWeightSpace I hT.isTorus (-α.1))
    (hf1 : B f (rootDer I hred hT α.2) = 1) {γ : Cocharacter k (Spec[k] A)} (hγ : CocharFactorsThrough I γ)
    (hγα : cocharLatticeOf I γ hγ = (weylRootDatum I hred hT).coroot α.1) :
    (∃ c : k, ⁅rootDer I hred hT α.2, f⁆ = c • cocharDer k γ) ∧ ⁅rootDer I hred hT α.2, f⁆ ∈ pointDerivationKill (k := k) I ∧
      ∀ y ∈ pointDerivationKill (k := k) I, dchar I α.1 y = B ⁅rootDer I hred hT α.2, f⁆ y := by
  have hf0 : f ≠ 0 := fun h => by rw [h, map_zero, LinearMap.zero_apply] at hf1; exact zero_ne_one hf1
  obtain ⟨c, -, hc⟩ := exists_lie_neg_eq_smul_cocharDer I hred hT α.2 hγ hγα (rootDer_mem_pdWeightSpace I hred hT α.2) (rootDer_ne_zero I hred hT α.2) hf hf0
  refine ⟨⟨c, hc⟩, hc ▸ Submodule.smul_mem _ _ (cocharDer_mem_pointDerivationKill I hγ), fun y hy => ?_⟩
  have h1 : dchar I (-α.1) y = - dchar I α.1 y := map_neg (dcharHom hy) α.1
  rw [PointDerivation.lie_left_eq_lie_right_of_Ad_invariant B hB.inv, ← lie_skew, lie_eq_dchar_smul hT.isTorus hy hf, h1, neg_smul, neg_neg, map_smul,
    hB.symm.eq, hf1, smul_eq_mul, mul_one]

/-- **The dual form on roots.** `(α|ν) B(h_α, h_α) = 2 ⟨ν, α^∨⟩`, for `h_α = dα^∨(1)`. -/
theorem charForm_root_mul (hB : IsInvLieForm B) (α : rootSet I hT.isTorus) (ν : CharLattice k I) {γ : Cocharacter k (Spec[k] A)}
    (hγ : CocharFactorsThrough I γ) (hγα : cocharLatticeOf I γ hγ = (weylRootDatum I hred hT).coroot α.1) :
    charForm hred hT hB α.1 ν * B (cocharDer k γ) (cocharDer k γ) = 2 * (((weylRootDatum I hred hT).coroot α.1 ν : ℤ) : k) := by
  obtain ⟨f, hf, hf1⟩ := hB.exists_dual_root (hred := hred) α
  obtain ⟨⟨c, hc⟩, h1, h2⟩ := hB.bracket_root α hf hf1 hγ hγα
  have hk := cocharDer_mem_pointDerivationKill I hγ
  have h3 := h2 _ hk
  rw [charForm_comm, charForm_eq hB ν h1 h2, hc, map_smul, smul_eq_mul, dchar_cocharDer hγ, hγα]
  rw [hc, map_smul, LinearMap.smul_apply, smul_eq_mul, dchar_cocharDer hγ, hγα, (weylRootDatum I hred hT).coroot_self α.2] at h3
  push_cast at h3
  linear_combination (-(((weylRootDatum I hred hT).coroot α.1 ν : ℤ) : k)) * h3

/-! ### The sum of the positive roots -/

open Classical in
/-- The sum `2ρ` of the positive roots. -/
noncomputable def twoRho (b : (reductiveRootDatum I hred hT).Base) : CharLattice k I :=
  haveI := finite_rootSet_subtype I hT
  letI := Fintype.ofFinite (rootSet I hT.isTorus)
  ∑ i : rootSet I hT.isTorus with b.IsPos i, i.1

variable {b : (reductiveRootDatum I hred hT).Base}

/-- `⟨2ρ, α^∨⟩ = 2` for a simple root `α`. -/
theorem coroot_twoRho {i : rootSet I hT.isTorus} (hi : i ∈ b.support) : (weylRootDatum I hred hT).coroot i.1 (twoRho b) = 2 := by
  classical
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  let _ := Fintype.ofFinite (rootSet I hT.isTorus)
  let P := reductiveRootDatum I hred hT
  let c : rootSet I hT.isTorus → ℤ := fun j => (weylRootDatum I hred hT).coroot i.1 j.1
  have hc : ∀ j, c (P.reflectionPerm i j) = - c j := fun j => by
    have h1 : (P.reflectionPerm i j).1 = j.1 - (weylRootDatum I hred hT).coroot i.1 j.1 • i.1 :=
      (show (P.reflectionPerm i j).1 = (weylRootDatum I hred hT).s i.1 • j.1 from rfl).trans ((weylRootDatum I hred hT).s_smul i.2 j.1)
    change (weylRootDatum I hred hT).coroot i.1 (P.reflectionPerm i j).1 = _
    rw [h1, map_sub, map_zsmul, (weylRootDatum I hred hT).coroot_self i.2, smul_eq_mul]
    change c j - c j * 2 = - c j
    ring
  have hinv : ∀ j, P.reflectionPerm i (P.reflectionPerm i j) = j := fun j => P.reflectionPerm_involutive i j
  have hii : ∀ j, j ≠ i → b.IsPos j → P.reflectionPerm i j ≠ i := fun j _ hj h => by
    have h1 : j = P.reflectionPerm i i := (hinv j).symm.trans (congrArg (P.reflectionPerm i) h)
    have h2 : j.1 = -i.1 := by rw [h1]; exact LatticeReflectionDatum.s_smul_self i.2
    obtain ⟨y, hy⟩ := exists_posOn b
    have h3 := hy.pos_of_isPos hj
    have h4 := hy i hi
    rw [h2, map_neg] at h3
    omega
  have hS : ∑ j : rootSet I hT.isTorus with (b.IsPos j ∧ j ≠ i), c j = 0 := by
    have h1 : ∑ j : rootSet I hT.isTorus with (b.IsPos j ∧ j ≠ i), c j = ∑ j : rootSet I hT.isTorus with (b.IsPos j ∧ j ≠ i), - c j :=
      Finset.sum_nbij' (P.reflectionPerm i) (P.reflectionPerm i)
        (fun j hj => by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2.1.reflectionPerm hi hj.2.2, hii j hj.2.2 hj.2.1⟩)
        (fun j hj => by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2.1.reflectionPerm hi hj.2.2, hii j hj.2.2 hj.2.1⟩)
        (fun j _ => hinv j) (fun j _ => hinv j) (fun j _ => by rw [hc, neg_neg])
    rw [Finset.sum_neg_distrib] at h1
    omega
  have h2 : (weylRootDatum I hred hT).coroot i.1 (twoRho b) = ∑ j : rootSet I hT.isTorus with b.IsPos j, c j := by
    rw [twoRho, map_sum]
  have h3 : (Finset.univ.filter fun j : rootSet I hT.isTorus => b.IsPos j) = insert i (Finset.univ.filter fun j => b.IsPos j ∧ j ≠ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : j = i
    · subst h; simp [b.isPos_of_mem_support hi]
    · simp [h]
  rw [h2, h3, Finset.sum_insert (by simp), hS, add_zero]
  exact (weylRootDatum I hred hT).coroot_self i.2

/-! ### The action on primitive vectors -/

variable (b) in
/-- The scalar `(lam|lam) + (lam|2ρ)`. -/
noncomputable def casimirScalar (hB : IsInvLieForm B) (lam : CharLattice k I) : k := charForm hred hT hB lam lam + charForm hred hT hB lam (twoRho b)

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- **The Casimir operator on a primitive vector.** If `v` has weight `lam` and is killed by the positive root spaces of `Lie(G)` then
`Ω v = ((lam|lam) + (lam|2ρ)) v`. -/
theorem IsRational.casimir_apply (hρ : IsRational ρ) (hB : IsInvLieForm B) {lam : CharLattice k I} {v : V} (hv : v ∈ wt I ρ lam)
    (hprim : ∀ i : rootSet I hT.isTorus, b.IsPos i → hρ.lie (rootDer I hred hT i.2) v = 0) : hρ.casimir hB v = casimirScalar b hB lam • v := by
  classical
  have := finite_rootSet_subtype I hT
  let _ := Fintype.ofFinite (rootSet I hT.isTorus)
  let H := pointDerivationKill (k := k) I
  have hBH : (B.restrict H).Nondegenerate := hB.restrict_nondegenerate hred hT
  let h := Module.finBasis k H
  let h' := (B.restrict H).dualBasis hBH h
  let e : rootSet I hT.isTorus → PointDerivation k A := fun α => rootDer I hred hT α.2
  have he : ∀ α, e α ∈ pdWeightSpace I hT.isTorus α.1 := fun α => rootDer_mem_pdWeightSpace I hred hT α.2
  choose f hf hf1 using fun α : rootSet I hT.isTorus => hB.exists_dual_root (hred := hred) α
  have hH0 : ∀ x ∈ H, x ∈ pdWeightSpace I hT.isTorus 0 := fun x hx => by rw [pdWeightSpace_zero_of_isReductive I hred hT]; exact hx
  have hsum : ∀ z, z = ∑ j, B (Sum.elim (fun i => (h' i).1) f j) z • Sum.elim (fun i => (h i).1) e j := fun z => by
    refine lie_induction hred hT (P := fun z => z = ∑ j, B (Sum.elim (fun i => (h' i).1) f j) z • Sum.elim (fun i => (h i).1) e j)
      (fun x y hx hy => ?_) (fun x hx => ?_) (fun β hβ x hx => ?_) z
    · conv_lhs => rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul]
    · rw [Fintype.sum_sum_type]
      have h1 : ∀ α, B (f α) x = 0 := fun α =>
        bilin_eq_zero_of_mem_pdWeightSpace I hT.isTorus B hB.inv (by rw [add_zero]; exact neg_ne_zero.2 α.2.1) (hf α) (hH0 x hx)
      have h2 := congrArg Subtype.val (eq_sum_dualBasis hBH ⟨x, hx⟩)
      simp only [Sum.elim_inl, Sum.elim_inr, h1, zero_smul, Finset.sum_const_zero, add_zero]
      refine h2.trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    · rw [Fintype.sum_sum_type]
      have h1 : ∀ i, B (h' i).1 x = 0 := fun i =>
        bilin_eq_zero_of_mem_pdWeightSpace I hT.isTorus B hB.inv (by rw [zero_add]; exact hβ.1) (hH0 _ (h' i).2) hx
      simp only [Sum.elim_inl, Sum.elim_inr, h1, zero_smul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (⟨β, hβ⟩ : rootSet I hT.isTorus) (fun α _ hα => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · rw [pdWeightSpace_eq_span_rootDer I hred hT hβ] at hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [map_smul, hf1 ⟨β, hβ⟩, smul_eq_mul, mul_one]
      · rw [bilin_eq_zero_of_mem_pdWeightSpace I hT.isTorus B hB.inv (fun h0 => hα (Subtype.ext ?_)) (hf α) hx, zero_smul]
        exact (neg_add_eq_zero.1 h0)
  rw [hρ.casimir_eq hB hsum, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, casimirScalar, add_smul]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_apply_eq_comp]
  congr 1
  · rw [charForm_apply, dualForm, contract, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hρ.lie_of_mem_wt hv (h' i).2, map_smul, hρ.lie_of_mem_wt hv (h i).2, smul_smul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', mul_comm]
    rfl
  · rw [twoRho, map_sum, Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with hα
    · obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot α.1)
      obtain ⟨-, h1, h2⟩ := hB.bracket_root α (hf α) (hf1 α) hγ hγα
      have h3 := LinearMap.congr_fun (hρ.lie_lie (e α) (f α)) v
      rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hprim α hα, map_zero, sub_zero] at h3
      rw [← h3, hρ.lie_of_mem_wt hv h1, charForm_eq hB lam h1 h2]
    · have hneg := (isPos_or_neg (b := b) α).resolve_left hα
      have h1 := hf α
      rw [pdWeightSpace_eq_span_rootDer I hred hT (neg_mem_rootSet I hred hT α.2)] at h1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      rw [← hc, map_smul, LinearMap.smul_apply, hprim _ hneg, smul_zero, map_zero]

/-- The Casimir operator on a vector of weight `lam` which is fixed by the positive root subgroups. -/
theorem IsRational.casimir_apply_of_fixed (hρ : IsRational ρ) (hB : IsInvLieForm B) {lam : CharLattice k I} {v : V} (hv : v ∈ wt I ρ lam)
    (hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v) : hρ.casimir hB v = casimirScalar b hB lam • v :=
  hρ.casimir_apply hB hv fun i hi => hρ.lie_rootDer_of_fixed i.2 (hfix i hi)

/-- The Casimir operator is a scalar on a highest weight module. -/
theorem IsHwModule.casimir_eq (hρ : IsRational ρ) (hB : IsInvLieForm B) {lam : CharLattice k I} {v : V} (h : IsHwModule b ρ lam v) (w : V) :
    hρ.casimir hB w = casimirScalar b hB lam • w := hρ.casimir_eq_smul_of_gen hB h.gen (hρ.casimir_apply_of_fixed hB h.mem_wt h.fixed) w

/-- **Linked weights have the same Casimir scalar.** -/
theorem Linked.casimirScalar_eq (hB : IsInvLieForm B) {mu lam : CharLattice k I} (h : Linked b mu lam) : casimirScalar b hB mu = casimirScalar b hB lam := by
  obtain ⟨m, σ, v, hσ, h1, X, Y, -, h2⟩ := h
  have hY := hσ.sub Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw
  have hYX := isRational_subquot hσ X Y
  obtain ⟨w, hw, hw0, hfix⟩ := h2.exists_fixed hYX
  have h3 := hY.casimir_eq_smul_of_injective hσ hB Y.toSubmodule.subtype (fun _ _ => rfl) Y.toSubmodule.injective_subtype (h1.casimir_eq hσ hB)
  have h4 := hY.casimir_eq_smul_of_surjective hYX hB (Submodule.mkQ _) (fun _ _ => rfl) (Submodule.mkQ_surjective _) h3 w
  rw [hYX.casimir_apply_of_fixed hB hw hfix] at h4
  exact smul_left_injective k hw0 h4

/-! ### The integral version -/

/-- The elements of `posCone b` are integral combinations of the simple roots. -/
theorem exists_sum_of_mem_posCone {x : CharLattice k I} (h : x ∈ posCone b) : ∃ n : rootSet I hT.isTorus → ℤ, x = ∑ i ∈ b.support, n i • i.1 := by
  classical
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) fun h => absurd hi h, Pi.single_eq_same, one_smul]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, rfl⟩ := hx; obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] [FiniteDimensional k V] in
theorem wtGram_eq_sum (S : Finset (CharLattice k I)) (hS : ∀ ν, wt I ρ ν ≠ ⊥ → ν ∈ S) (y z : CocharLattice k I) :
    wtGram ρ I y z = ∑ ν ∈ S, (Module.finrank k (wt I ρ ν) : ℤ) * (y ν * z ν) := by
  refine finsum_eq_sum_of_support_subset _ fun ν hν => hS ν fun h0 => hν ?_
  change (Module.finrank k (wt I ρ ν) : ℤ) * _ = 0
  rw [h0, finrank_bot, Nat.cast_zero, zero_mul]

theorem casimirScalar_sub (hB : IsInvLieForm B) (mu lam : CharLattice k I) :
    casimirScalar b hB lam - casimirScalar b hB mu = charForm hred hT hB (lam - mu) (lam + mu + twoRho b) := by
  rw [casimirScalar, casimirScalar, map_sub, AddMonoidHom.sub_apply]
  simp only [map_add]
  rw [charForm_comm hB mu lam]
  ring

/-- **Linked weights, integral version.** Let `V` be a rational module whose trace form is nondegenerate, and `T_α = ∑_ν dim(V_ν) ⟨ν, α^∨⟩²`. Let `q_α` be
integers with `q_α T_α = N` for all simple roots `α`, where `p ∤ N`; so `q_α` is proportional to the squared length of `α`. If `Linked b mu lam` and
`lam - mu = ∑ n_α α`, then `p` divides `∑ n_α q_α (⟨lam + mu, α^∨⟩ + 2)`. -/
theorem Linked.dvd_sum (p : ℕ) [CharP k p] (hp2 : p ≠ 2) (hρ : IsRational ρ) (hnd : hρ.traceForm.Nondegenerate) {q : rootSet I hT.isTorus → ℤ} {N : ℤ}
    (hq : ∀ i ∈ b.support, q i * wtGram ρ I ((weylRootDatum I hred hT).coroot i.1) ((weylRootDatum I hred hT).coroot i.1) = N) (hN : ¬ (p : ℤ) ∣ N)
    {mu lam : CharLattice k I} (h : Linked b mu lam) {n : rootSet I hT.isTorus → ℤ} (hn : lam - mu = ∑ i ∈ b.support, n i • i.1) :
    (p : ℤ) ∣ ∑ i ∈ b.support, n i * q i * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) := by
  have hB := hρ.isInvForm_traceForm hnd
  have hN0 : (N : k) ≠ 0 := fun h0 => hN ((CharP.intCast_eq_zero_iff k p N).1 h0)
  have h20 : (2 : k) ≠ 0 := fun h0 => by
    have h1 : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h0)
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h2 | h2
    · exact CharP.char_ne_one k p h2
    · exact hp2 h2
  have h1 : charForm hred hT hB (lam - mu) (lam + mu + twoRho b) = 0 := by rw [← casimirScalar_sub, h.casimirScalar_eq hB, sub_self]
  have key : ∀ i ∈ b.support, (N : k) * charForm hred hT hB i.1 (lam + mu + twoRho b) =
      2 * ((q i * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) : ℤ) : k) := fun i hi => by
    obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot i.1)
    have h2 := charForm_root_mul hB i (lam + mu + twoRho b) hγ hγα
    rw [IsRational.traceForm_apply, hρ.trace_lie_cocharDer (hT := hT) hγ hγ, hγα,
      map_add ((weylRootDatum I hred hT).coroot i.1) (lam + mu), coroot_twoRho hi] at h2
    rw [← hq i hi, Int.cast_mul, Int.cast_mul]
    linear_combination (q i : k) * h2
  rw [hn, map_sum, AddMonoidHom.finsetSum_apply] at h1
  have h3 : (2 : k) * ((∑ i ∈ b.support, n i * q i * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) : ℤ) : k) = 0 := by
    have h4 := congrArg ((N : k) * ·) h1
    simp only [mul_zero, Finset.mul_sum] at h4
    rw [← h4, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, mul_left_comm, key i hi, mul_assoc, Int.cast_mul (n i)]
    ring
  exact (CharP.intCast_eq_zero_iff k p _).1 ((mul_eq_zero.1 h3).resolve_left h20)

variable (b) in
/-- `C(lam) = F(lam, lam + 2ρ) / 2` for a `ℚ`-valued form `F` on `X(T)`. -/
noncomputable def casimirRat (F : CharLattice k I →+ CharLattice k I →+ ℚ) (lam : CharLattice k I) : ℚ := F lam (lam + twoRho b) / 2

/-- **Linked weights, with an invariant form on `X(T)`.** Let `F` be a symmetric `ℚ`-valued form on `X(T)` with `2 F(α, x) = F(α, α) ⟨x, α^∨⟩` for the simple
roots `α`, and `M`, `q_α` integers with `q_α = M F(α, α) / 2`, such that `q_α ∑_ν dim(V_ν) ⟨ν, α^∨⟩² = N` with `p ∤ N`, where `V` is a rational module with
nondegenerate trace form. If `Linked b mu lam` then `p` divides the integer `M (C(lam) - C(mu))`. -/
theorem Linked.dvd_of_form (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (hρ : IsRational ρ) (hnd : hρ.traceForm.Nondegenerate)
    (F : CharLattice k I →+ CharLattice k I →+ ℚ) (hF : ∀ x y, F x y = F y x)
    (hFr : ∀ i ∈ b.support, ∀ x, 2 * F i.1 x = F i.1 i.1 * (((weylRootDatum I hred hT).coroot i.1 x : ℤ) : ℚ)) {M : ℤ} {q : rootSet I hT.isTorus → ℤ}
    (hqF : ∀ i ∈ b.support, (q i : ℚ) = M * F i.1 i.1 / 2) {N : ℤ}
    (hq : ∀ i ∈ b.support, q i * wtGram ρ I ((weylRootDatum I hred hT).coroot i.1) ((weylRootDatum I hred hT).coroot i.1) = N) (hN : ¬ (p : ℤ) ∣ N)
    {mu lam : CharLattice k I} (h : Linked b mu lam) {z : ℤ} (hz : (z : ℚ) = M * (casimirRat b F lam - casimirRat b F mu)) : (p : ℤ) ∣ z := by
  classical
  -- `lam - mu` is a sum of simple roots
  obtain ⟨n, hn⟩ := exists_sum_of_mem_posCone h.sub_mem
  have h1 := h.dvd_sum p hp2 hρ hnd hq hN hn
  have h2 : (2 * z : ℤ) = ∑ i ∈ b.support, n i * q i * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) := by
    have h3 : casimirRat b F lam - casimirRat b F mu = F (lam - mu) (lam + mu + twoRho b) / 2 := by
      rw [casimirRat, casimirRat, map_sub, AddMonoidHom.sub_apply]
      simp only [map_add]
      rw [hF mu lam]
      ring
    have h4 : ((2 * z : ℤ) : ℚ) = ((∑ i ∈ b.support, n i * q i * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) : ℤ) : ℚ) := by
      rw [Int.cast_mul, hz, h3, hn, map_sum, AddMonoidHom.finsetSum_apply, Int.cast_sum]
      have h5 : ∀ i ∈ b.support, ((n i * q i * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) : ℤ) : ℚ) =
          M * (n i • F i.1 (lam + mu + twoRho b)) := fun i hi => by
        have h6 := hFr i hi (lam + mu + twoRho b)
        rw [map_add ((weylRootDatum I hred hT).coroot i.1), coroot_twoRho hi] at h6
        rw [Int.cast_mul, Int.cast_mul, hqF i hi, zsmul_eq_mul]
        push_cast at h6 ⊢
        linear_combination (-(M : ℚ) * n i / 2) * h6
      rw [Finset.sum_congr rfl h5, ← Finset.mul_sum]
      simp only [map_zsmul, AddMonoidHom.zsmul_apply]
      push_cast
      ring
    exact_mod_cast h4
  rw [← h2] at h1
  refine (Int.Prime.dvd_mul' hp.1 h1).resolve_left fun h3 => hp2 ?_
  exact (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 (by exact_mod_cast h3)

/-! ### A criterion for the trace form to be nondegenerate -/

/-- The trace form of `V` is nondegenerate if its Gram determinant on `rank(T)` cocharacters `y_i` of `T` is nonzero in `k`, and
`∑_ν dim(V_ν) ⟨ν, α^∨⟩²` is nonzero in `k` for the simple roots `α`. -/
theorem nondegenerate_of_gram (b : (reductiveRootDatum I hred hT).Base) (hρ : IsRational ρ) {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → CocharLattice k I)
    (hcard : Fintype.card ι = Module.finrank ℤ (CharLattice k I)) (hdet : (Matrix.of fun i j => ((wtGram ρ I (y i) (y j) : ℤ) : k)).det ≠ 0)
    (hroot : ∀ i ∈ b.support, ((wtGram ρ I ((weylRootDatum I hred hT).coroot i.1) ((weylRootDatum I hred hT).coroot i.1) : ℤ) : k) ≠ 0) :
    hρ.traceForm.Nondegenerate := by
  classical
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  set B := hρ.traceForm with hBdef
  have hs := hρ.traceForm_isSymm
  have hinv := hρ.traceForm_Ad
  let H := pointDerivationKill (k := k) I
  choose γ hγ hγy using fun i => exists_cocharLatticeOf_eq I hT.isTorus (y i)
  have hG : ∀ i j, B (cocharDer k (γ i)) (cocharDer k (γ j)) = ((wtGram ρ I (y i) (y j) : ℤ) : k) := fun i j => by
    rw [hBdef, IsRational.traceForm_apply, hρ.trace_lie_cocharDer (hT := hT) (hγ i) (hγ j), hγy, hγy]
  -- the vectors `dy_i(1)` span `Lie(T)`
  let h : ι → H := fun i => ⟨cocharDer k (γ i), cocharDer_mem_pointDerivationKill I (hγ i)⟩
  have hli : LinearIndependent k h := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : Matrix.vecMul c (Matrix.of fun i j => ((wtGram ρ I (y i) (y j) : ℤ) : k)) = 0 := by
      ext j
      have h2 := congrArg (fun x : H => B x.1 (cocharDer k (γ j))) hc
      simp only [AddSubmonoidClass.coe_finsetSum, map_sum, LinearMap.sum_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply] at h2
      rw [Pi.zero_apply, ← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (congrArg (c i * ·) (hG i j).symm).trans ?_
      exact (LinearMap.map_smul₂ B (c i) _ _).symm
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h1) i
  have hdim : Module.finrank k H ≤ Fintype.card ι := by
    let bX := Module.Free.chooseBasis ℤ (CharLattice k I)
    let ev : H →ₗ[k] (Module.Free.ChooseBasisIndex ℤ (CharLattice k I) → k) := LinearMap.pi fun i => dcharT I (bX i)
    have hev : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      refine Subtype.ext (eq_zero_of_dchar hT.isTorus x.2 fun μ => ?_)
      have h1 : dcharHom x.2 = 0 := by
        have h2 : (dcharHom x.2).toIntLinearMap = 0 := bX.ext fun i => congrFun hx i
        exact AddMonoidHom.ext fun ν => LinearMap.congr_fun h2 ν
      exact DFunLike.congr_fun h1 μ
    refine (LinearMap.finrank_le_finrank_of_injective hev).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, hcard, Module.finrank_eq_card_chooseBasisIndex]
  have hspan : Submodule.span k (Set.range h) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (le_antisymm hli.fintype_card_le_finrank hdim)
  -- the root spaces
  let P : rootSet I hT.isTorus → Prop := fun α => ∃ u ∈ pdWeightSpace I hT.isTorus α.1, ∃ v ∈ pdWeightSpace I hT.isTorus (-α.1), B u v ≠ 0
  have hP : ∀ α, P α := fun α => by
    refine RootPairing.Base.induction_reflect (b := b) α (p := P) (fun i ⟨u, hu, v, hv, huv⟩ => ?_) (fun i hi => ?_) fun i j ⟨u, hu, v, hv, huv⟩ _ => ?_
    · have h1 : ((reductiveRootDatum I hred hT).reflectionPerm i i).1 = -i.1 := LatticeReflectionDatum.s_smul_self (D := weylRootDatum I hred hT) i.2
      refine ⟨v, h1 ▸ hv, u, ?_, by rwa [hs.eq] at huv⟩
      rw [h1, neg_neg]; exact hu
    · obtain ⟨γ, hγ, hγi⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot i.1)
      obtain ⟨e, he, f, hf, -, -, hef, hhe, -⟩ := exists_sl2Triple I hred hT i.2 hγ hγi
      refine ⟨e, he, f, hf, fun h0 => hroot i hi ?_⟩
      have h1 := PointDerivation.lie_left_eq_lie_right_of_Ad_invariant B hinv (cocharDer k γ) e f
      rw [hhe, hef, map_smul, LinearMap.smul_apply, h0, smul_zero] at h1
      rw [← hγi, ← hρ.trace_lie_cocharDer (hT := hT) hγ hγ, ← IsRational.traceForm_apply]
      exact h1.symm
    · obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective ((weylRootDatum I hred hT).s j.1)
      have h1 : ((reductiveRootDatum I hred hT).reflectionPerm j i).1 = (QuotientGroup.mk n : WeylGroup k I) • i.1 := by rw [hn]; rfl
      refine ⟨Ad n.1 u, ?_, Ad n.1 v, ?_, by rwa [hinv]⟩
      · rw [h1, ← map_Ad_pdWeightSpace_smul I hred hT i.2 n]; exact Submodule.mem_map_of_mem hu
      · rw [h1, ← smul_neg, ← map_Ad_pdWeightSpace_smul I hred hT (neg_mem_rootSet I hred hT i.2) n]; exact Submodule.mem_map_of_mem hv
  -- a vector in the radical
  refine (nondegenerate_iff_of_symm hs).2 fun x hx => ?_
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
  rw [← torusWeightProj_sum I hT.isTorus hS x]
  refine Finset.sum_eq_zero fun β _ => ?_
  have hm : torusWeightProj I hT.isTorus β x ∈ pdWeightSpace I hT.isTorus β := ⟨x, rfl⟩
  by_cases h1 : β = 0
  · subst h1
    have h2 : ∀ z ∈ H, B (torusWeightProj I hT.isTorus 0 x) z = 0 := fun z hz => by
      rw [← bilin_eq_bilin_torusWeightProj I hT.isTorus B hinv 0 x (by rw [neg_zero, pdWeightSpace_zero_of_isReductive I hred hT]; exact hz)]
      exact hx z
    rw [pdWeightSpace_zero_of_isReductive I hred hT] at hm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspan ▸ Submodule.mem_top : (⟨_, hm⟩ : H) ∈ Submodule.span k (Set.range h))
    have h3 : Matrix.vecMul c (Matrix.of fun i j => ((wtGram ρ I (y i) (y j) : ℤ) : k)) = 0 := by
      ext j
      have h4 := congrArg (fun x : H => B x.1 (cocharDer k (γ j))) hc
      simp only [AddSubmonoidClass.coe_finsetSum, map_sum, LinearMap.sum_apply] at h4
      rw [h2 _ (cocharDer_mem_pointDerivationKill I (hγ j))] at h4
      rw [Pi.zero_apply, ← h4]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (congrArg (c i * ·) (hG i j).symm).trans ?_
      exact (LinearMap.map_smul₂ B (c i) _ _).symm
    have h5 := Matrix.eq_zero_of_vecMul_eq_zero hdet h3
    have h6 := congrArg Subtype.val hc
    rw [h5] at h6
    simpa using h6.symm
  · by_cases h2 : pdWeightSpace I hT.isTorus β = ⊥
    · rwa [h2, Submodule.mem_bot] at hm
    · by_contra h3
      obtain ⟨v, -, hv⟩ := exists_bilin_ne_zero_of_torusWeightProj_ne_zero I hT.isTorus B hinv (hP ⟨β, h1, h2⟩)
        (by rw [pdWeightSpace_eq_span_rootDer I hred hT ⟨h1, h2⟩]; exact finrank_span_singleton (rootDer_ne_zero I hred hT _)) h3
      exact hv (hx v)

end Reductive

end GroupScheme
end AlgebraicGeometry

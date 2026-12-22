import AlgGroups.Structure.Lie.WeightSpaceMap
import AlgGroups.Structure.RootDatum.DominantBase
import AlgGroups.Structure.Lie.Cochar
import AlgGroups.Structure.Lie.SubgroupRoots
import AlgGroups.Structure.RootSubgroups.Weyl
import AlgGroups.Structure.LeviCentre
import AlgGroups.Structure.Roots
import AlgGroups.Structure.TorusCent

/-!
# Weight spaces of a subtorus

Let `S ≤ T` be tori of an affine group scheme `G = Spec A` over an algebraically closed field `k`,
with `T = Spec (A ⧸ I_T)` and `S = Spec (A ⧸ I_S)`, `I_T ≤ I_S`.  This file relates the
weight spaces of `S` and of `T` on `Lie G`, and the dynamic weight spaces of cocharacters through `S`.

## Main results

* `subtorusRes`, `cocharLatticeOf_subtorusRes`: restriction `X(T) → X(S)`, and `Y(S) → Y(T)` is
  composition with it.
* `pPow_mem_dynWeightSpace_smul`, `pPow_mem_pdWeightSpace_smul`: the `p`-map multiplies weights by `p`.
* `pdWeightSpace_subtorusRes_eq_iSup`: a nonzero `S`-weight space is the sum of the `T`-root spaces
  restricting to it.
* `lieFixed_inf_lieUnipotent_le_iSup_pdWeightSpace`: `Lie(G)^J ∩ Lie Q_c` is spanned by `J`-fixed
  `S`-weight vectors of positive `c`-weight.
* `torusWeightProj_Ad`, `Ad_mem_pdWeightSpace`: the weight spaces of `S` are stable under `Ad g`
  for `g ∈ C_G(S)(k)`; `Ad_eq_smul_of_mem_pdWeightSpace`.
* `mem_dynWeightSpace_of_mem_pdWeightSpace` and the Levi / unipotent membership lemmas for dynamic
  weight spaces; `mem_dynWeightSpace_cocharRestrict`.
* `eq_zero_of_mem_pdWeightSpace_nsmul_of_isReductive`: roots of a connected reductive subgroup are
  not divisible by an odd prime.
* `exists_nsmul_mem_span_rootsZero` and `subtorusRes_root_eq_zero_of_mem_leviRoots`: roots of
  `C_G(S)` restrict trivially to `S`, and a multiple of an `S`-trivial character lies in the span of
  those roots (this uses that `S` is maximal among tori centralising a given subgroup).
* `pointDerivationKill_dynamicLeviIdeal_inf_dynWeightSpace`: `Lie L_G(γ₁) ∩ Lie(G)_{c, n}` is the
  sum of the root spaces with `⟨α, γ₁⟩ = 0`, `⟨α, c⟩ = n`.

The decomposition of `Lie G` into weight spaces of a torus follows Borel, *Linear Algebraic Groups*,
§8, and Springer, *Linear Algebraic Groups*, §8.2.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-! ### Restriction of characters to a subtorus -/

section Res

variable (I_T I_S : Ideal A) [I_T.IsHopfIdeal k] [I_S.IsHopfIdeal k]

variable (k) in
/-- The quotient map `A ⧸ I_T → A ⧸ I_S` for `I_T ≤ I_S` (restriction to `S ≤ T`). -/
noncomputable def subtorusQuot (hle : I_T ≤ I_S) : (A ⧸ I_T) →ₐc[k] (A ⧸ I_S) :=
  quotLiftBialgHom I_T ((Bialgebra.Quotient.mkBialgHom (R := k) I_S).comp (BialgHom.id k A))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))

omit [IsAlgClosed k] in
lemma subtorusQuot_mk (hle : I_T ≤ I_S) (a : A) :
    subtorusQuot k I_T I_S hle (Ideal.Quotient.mk I_T a) = Ideal.Quotient.mk I_S a := rfl

variable (k) in
/-- The restriction `res_S : X(T) → X(S)` for `S = Spec (A ⧸ I_S) ≤ T = Spec (A ⧸ I_T)`. -/
noncomputable def subtorusRes (hle : I_T ≤ I_S) : CharLattice k I_T →+ CharLattice k I_S :=
  charLatticeRes (BialgHom.id k A) I_T I_S hle

omit [IsAlgClosed k] in
lemma subtorusRes_val (hle : I_T ≤ I_S) (x : CharLattice k I_T) :
    (Additive.toMul (subtorusRes k I_T I_S hle x)).val =
      subtorusQuot k I_T I_S hle (Additive.toMul x).val := rfl

omit [IsAlgClosed k] in
/-- For `S ≤ T` and a cocharacter `γ` through `S`, the class of `γ` in `Y(T)` is
`χ ↦ ⟨res_S χ, γ⟩`. -/
theorem cocharLatticeOf_subtorusRes (hle : I_T ≤ I_S)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I_S γ) :
    cocharLatticeOf I_T γ (hγ.mono hle) =
      (cocharLatticeOf I_S γ hγ).comp (subtorusRes k I_T I_S hle) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
  have h1 := cocharQuot_groupLike I_T γ (hγ.mono hle) (Additive.toMul x)
  have h2 := cocharQuot_groupLike I_S γ hγ (Additive.toMul (subtorusRes k I_T I_S hle x))
  rw [← ha, cocharQuot_mk] at h1
  rw [subtorusRes_val, ← ha, subtorusQuot_mk, cocharQuot_mk] at h2
  exact AddMonoidAlgebra.single_left_injective one_ne_zero (h1.symm.trans h2)

end Res

/-! ### Weight spaces of a torus are stable under its centraliser -/

section WeightAd

omit [IsAlgClosed k] in
/-- For `g` centralising the diagonalizable subgroup `φ`, the universal `φ`-conjugation commutes
with conjugation by `g`. -/
private lemma diagUnivOrbit_conjAlgEquiv {M : Type u} [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (diagCentralizerIdeal k A φ) g) (a : A) :
    diagUnivOrbit φ (conjAlgEquiv g a) =
      AddMonoidAlgebra.mapAlgHom M (conjAlgEquiv g).toAlgHom (diagUnivOrbit φ a) := by
  set u : WithConv (A →ₐ[k] A) := WithConv.toConv (AlgHom.id k A)
  set g' : WithConv (A →ₐ[k] A) := convPost k A (Algebra.ofId k A) g
  have hg' : KillsIdeal k A (diagCentralizerIdeal k A φ) g' := fun b hb => by
    rw [convPost_ofConv_apply, hg b hb, map_zero]
  have hfix := (killsIdeal_diagCentralizerIdeal_iff A φ g').mp hg'
  have hc : convPost k A AddMonoidAlgebra.singleZeroAlgHom g' =
      convPost k A (Algebra.ofId k (AddMonoidAlgebra A M)) g := by
    rw [convPost_comp]
    congr 1
  have h1 := comp_conjAlgEquiv_of_algebra (diagOrbitHom A φ u) g
  have h2 : WithConv.toConv (conjAlgEquiv g).toAlgHom = g' * u * g'⁻¹ := by
    apply WithConv.ofConv_injective
    rw [← comp_conjAlgEquiv_of_algebra u g]
    rfl
  have h3 : diagOrbitHom A φ (WithConv.toConv (conjAlgEquiv g).toAlgHom) =
      convPost k A (AddMonoidAlgebra.mapAlgHom M (conjAlgEquiv g).toAlgHom)
        (diagOrbitHom A φ u) :=
    diagOrbitHom_eq_convPost A φ _
  have h4 : diagOrbitHom A φ (WithConv.toConv (conjAlgEquiv g).toAlgHom) =
      convPost k A (Algebra.ofId k (AddMonoidAlgebra A M)) g * diagOrbitHom A φ u *
        (convPost k A (Algebra.ofId k (AddMonoidAlgebra A M)) g)⁻¹ := by
    rw [h2, map_mul, map_mul, map_inv, hfix, hc]
  change (diagOrbitHom A φ u).ofConv (conjAlgEquiv g a) = _
  have e1 := AlgHom.congr_fun h1 a
  rw [AlgHom.comp_apply] at e1
  change (diagOrbitHom A φ u).ofConv ((conjAlgEquiv g).toAlgHom a) = _
  rw [e1, ← h4, h3, convPost_ofConv_apply]
  rfl

omit [IsAlgClosed k] in
/-- For `g` centralising `φ`, `diagConjCoeff φ m ∘ conj_g = conj_g ∘ diagConjCoeff φ m`. -/
private lemma diagConjCoeff_conjAlgEquiv {M : Type u} [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (diagCentralizerIdeal k A φ) g) (m : M) (a : A) :
    diagConjCoeff φ m (conjAlgEquiv g a) = conjAlgEquiv g (diagConjCoeff φ m a) := by
  change (diagUnivOrbit φ (conjAlgEquiv g a)).coeff m = _
  rw [diagUnivOrbit_conjAlgEquiv φ hg, AddMonoidAlgebra.coeff_mapAlgHom]
  rfl

variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

/-- **`Ad g` commutes with the weight projections of a torus `S` for `g ∈ C_G(S)(k)`.** -/
theorem torusWeightProj_Ad {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (centralizerIdeal k A I) g) (α : CharLattice k I)
    (D : PointDerivation k A) :
    torusWeightProj I hT α (Ad g D) = Ad g (torusWeightProj I hT α D) := by
  rw [centralizerIdeal_eq_diagCentralizerIdeal_torusChar I hT] at hg
  ext a
  rw [torusWeightProj_apply, Ad_apply, Ad_apply, torusWeightProj_apply,
    diagConjCoeff_conjAlgEquiv _ hg]

/-- **Each weight space `Lie(G)_χ` of a torus `S` is stable under `Ad g` for `g ∈ C_G(S)(k)`.** -/
theorem Ad_mem_pdWeightSpace {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (centralizerIdeal k A I) g) {α : CharLattice k I}
    {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT α) :
    Ad g D ∈ pdWeightSpace I hT α := by
  rw [mem_pdWeightSpace_iff] at hD ⊢
  rw [torusWeightProj_Ad I hT hg, hD]

end WeightAd

/-! ### The `p`-map on weight spaces -/

section PPow

variable [IsDomain A] [Algebra.FiniteType k A]

omit [IsDomain A] [Algebra.FiniteType k A] in
private lemma exists_units_zpow_ne {n m : ℤ} (h : n ≠ m) : ∃ s : kˣ, (s : k) ^ n ≠ (s : k) ^ m := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  set s0 := Units.mk0 x hx.1
  have hs0 : (s0 : k) ≠ 1 := hx.2
  have key : ∀ r : kˣ, (r : k) ^ n = (r : k) ^ m → (r : k) ^ (n - m) = 1 := fun r hr => by
    rw [zpow_sub₀ r.ne_zero, hr, div_self (zpow_ne_zero _ r.ne_zero)]
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with hd | hd
  · obtain ⟨r, hr⟩ := exists_units_zpow_eq (k := k) (neg_pos.mpr hd) s0
    refine ⟨r, fun hrr => hs0 ?_⟩
    rw [← hr, zpow_neg, key r hrr, inv_one]
  · obtain ⟨r, hr⟩ := exists_units_zpow_eq (k := k) hd s0
    exact ⟨r, fun hrr => hs0 (by rw [← hr, key r hrr])⟩

omit [IsDomain A] [Algebra.FiniteType k A] in
lemma cocharEval_mem_leviSubgroup (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (s : kˣ) :
    cocharEval (k := k) γ s ∈ leviSubgroup k k γ :=
  (killsIdeal_levi_iff k _).mp ((killsIdeal_dynamicLeviIdeal_iff_commute γ _).mpr fun lam => by
    rw [← cocharEval_mul, ← cocharEval_mul, mul_comm])

/-- `Ad(γ(s)) D = s ^ n • D` for `D` of `γ`-weight `n`. -/
theorem Ad_cocharEval_of_mem_dynWeightSpace (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {n : ℤ} {D : PointDerivation k A} (hD : D ∈ dynWeightSpace γ n) (s : kˣ) :
    Ad (cocharEval (k := k) γ s) D = (s : k) ^ n • D := by
  classical
  have hI := isTorusIdeal_cocharImageIdeal (k := k) γ
  have _ := hI.isHopfIdeal
  have hγ : CocharFactorsThrough (cocharImageIdeal k γ) γ :=
    fun a ha => (mem_cocharImageIdeal γ a).mp ha
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero _ hI.isTorus
  rw [← torusWeightProj_sum _ hI.isTorus hS D, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← (mem_dynWeightSpace_iff γ n D).mp hD, torusWeightProj_pdWeightProj _ hI.isTorus γ hγ]
  split_ifs with h
  · rw [Ad_cocharEval_of_mem_pdWeightSpace _ hI.isTorus hγ s
      (torusWeightProj_mem_pdWeightSpace _ _ _ _), h]
  · rw [map_zero, smul_zero]

/-- A derivation on which `Ad(γ(s))` acts by `s ^ m` has `γ`-weight `m`. -/
theorem mem_dynWeightSpace_of_Ad (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {m : ℤ}
    {E : PointDerivation k A}
    (h : ∀ s : kˣ, Ad (cocharEval (k := k) γ s) E = (s : k) ^ m • E) :
    E ∈ dynWeightSpace γ m := by
  have hn : ∀ n, n ≠ m → pdWeightProj γ n E = 0 := by
    intro n hnm
    obtain ⟨s, hs⟩ := exists_units_zpow_ne (k := k) hnm
    have h1 := pdWeightProj_Ad (cocharEval_mem_leviSubgroup γ s) n E
    rw [h s, map_smul, Ad_cocharEval_of_mem_dynWeightSpace γ ⟨E, rfl⟩ s] at h1
    have h2 : ((s : k) ^ n - (s : k) ^ m) • pdWeightProj γ n E = 0 := by
      rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hs)
  rw [mem_dynWeightSpace_iff]
  have : pdWeightProj γ m E - E = 0 := eq_zero_of_forall_pdWeightProj_eq_zero γ fun n => by
    rw [map_sub, pdWeightProj_comp]
    by_cases hnm : n = m
    · subst hnm; simp
    · rw [ite_eq_right hnm, hn n hnm, sub_zero]
  exact sub_eq_zero.mp this

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The `p`-map sends `𝔤(γ, n)` into `𝔤(γ, p n)`. -/
theorem pPow_mem_dynWeightSpace_smul (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {n : ℤ}
    {D : PointDerivation k A} (hD : D ∈ dynWeightSpace γ n) :
    pPow p D ∈ dynWeightSpace γ ((p : ℤ) * n) :=
  mem_dynWeightSpace_of_Ad γ fun s => by
    rw [Ad_pPow, Ad_cocharEval_of_mem_dynWeightSpace γ hD s, pPow_smul, ← zpow_natCast,
      ← zpow_mul, mul_comm n]

end PPow

section PPowTorus

variable [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- A vector on which every `γ(s)`, `γ ∈ Y(S)`, acts by `s ^ ⟨χ, γ⟩` has `S`-weight `χ`. -/
private lemma mem_pdWeightSpace_of_forall_Ad
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hS : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {χ : CharLattice k I} {E : PointDerivation k A}
    (h : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ) (s : kˣ),
      Ad (cocharEval (k := k) γ s) E = (s : k) ^ cocharLatticeOf I γ hγ χ • E) :
    E ∈ pdWeightSpace I hS χ := by
  have h0 : ∀ β, β ≠ χ → torusWeightProj I hS β E = 0 := by
    intro β hβ
    obtain ⟨y, hy⟩ := exists_cocharLattice_forall_ne_zero I hS {β - χ} (by simpa [sub_eq_zero] using hβ)
    obtain ⟨γ, hγ, rfl⟩ := exists_cocharLatticeOf_eq I hS y
    have hne : cocharLatticeOf I γ hγ β ≠ cocharLatticeOf I γ hγ χ := by
      simpa [sub_eq_zero] using hy (β - χ) (Finset.mem_singleton_self _)
    obtain ⟨s, hs⟩ := exists_units_zpow_ne (k := k) hne
    have hk := (cocharFactorsThrough_iff_forall_cocharEval I γ).mp hγ s
    have hcent : KillsIdeal k A (centralizerIdeal k A I) (cocharEval (k := k) γ s) :=
      (killsIdeal_centralizerIdeal_kPoints_iff k A I _).mpr fun g hg =>
        mul_inv_eq_iff_eq_mul.mpr (mul_comm_of_killsIdeal_isTorus I hS hk hg)
    have h1 := torusWeightProj_Ad I hS hcent β E
    rw [h γ hγ s, map_smul, Ad_cocharEval_of_mem_pdWeightSpace I hS hγ s
      (torusWeightProj_mem_pdWeightSpace I hS β E)] at h1
    have h2 : ((s : k) ^ cocharLatticeOf I γ hγ β - (s : k) ^ cocharLatticeOf I γ hγ χ) •
        torusWeightProj I hS β E = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hs)
  obtain ⟨F, hF⟩ := exists_finset_torusWeightProj_eq_zero I hS
  rw [← torusWeightProj_sum I hS hF E]
  refine Submodule.sum_mem _ fun β _ => ?_
  by_cases hβ : β = χ
  · rw [hβ]; exact torusWeightProj_mem_pdWeightSpace I hS χ E
  · rw [h0 β hβ]; exact Submodule.zero_mem _

/-- Torus form: The `p`-map sends `𝔤_χ` into `𝔤_{pχ}`. `G` need not be connected. -/
theorem pPow_mem_pdWeightSpace_smul (p : ℕ) [Fact p.Prime] [CharP k p]
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {χ : CharLattice k I}
    {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT χ) :
    pPow p D ∈ pdWeightSpace I hT (p • χ) :=
  mem_pdWeightSpace_of_forall_Ad I hT fun γ hγ s => by
    rw [Ad_pPow, Ad_cocharEval_of_mem_pdWeightSpace I hT hγ s hD, pPow_smul, map_nsmul, nsmul_eq_mul,
      ← zpow_natCast, ← zpow_mul, mul_comm (p : ℤ)]

end PPowTorus

/-! ### Weight spaces of a subtorus -/

section Subtorus

variable [IsDomain A] [Algebra.FiniteType k A]
variable (I_T I_S : Ideal A) [I_T.IsHopfIdeal k] [I_S.IsHopfIdeal k] (hle : I_T ≤ I_S)
variable (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)))
variable (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))

omit [IsDomain A] [Algebra.FiniteType k A] in
/-- `S ≤ T → G` is `T → G` followed by `k[X(T)] → k[X(S)]`. -/
private lemma torusChar_subtorus (a : A) :
    torusChar I_S hS a = AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I_T) k k
      (subtorusRes k I_T I_S hle) (torusChar I_T hT a) := by
  have key : (torusCharEquiv I_S hS).toBialgHom.toAlgHom.comp
      (subtorusQuot k I_T I_S hle).toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I_T) k k
        (subtorusRes k I_T I_S hle)).comp (torusCharEquiv I_T hT).toBialgHom.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I_T) (torusCharEquiv I_T hT)
    intro x
    change torusCharEquiv I_S hS (subtorusQuot k I_T I_S hle x.val) =
      AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I_T) k k (subtorusRes k I_T I_S hle)
        (torusCharEquiv I_T hT x.val)
    change torusCharEquiv I_S hS (Additive.toMul (subtorusRes k I_T I_S hle (Additive.ofMul x))).val
      = _
    rw [torusCharEquiv_groupLike, torusCharEquiv_groupLike, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  exact AlgHom.congr_fun key (Ideal.Quotient.mk I_T a)

omit [IsDomain A] [Algebra.FiniteType k A] in
open Classical in
/-- The `α`-component (for `T`) of the `ψ`-component (for `S`). -/
private lemma torusWeightProj_torusWeightProj_subtorus (α : CharLattice k I_T) (ψ : CharLattice k I_S)
    (D : PointDerivation k A) :
    torusWeightProj I_T hT α (torusWeightProj I_S hS ψ D) =
      if subtorusRes k I_T I_S hle α = ψ then torusWeightProj I_T hT α D else 0 :=
  pdDiagWeightProj_mapDomain_comp (M := CharLattice k I_T) (torusChar I_T hT)
    (subtorusRes k I_T I_S hle) (torusChar I_S hS) (torusChar_subtorus I_T I_S hle hT hS) α ψ D

omit [IsDomain A] in
/-- For `ψ ≠ 0`, `𝔤_ψ(S) = ⨁_{α ∈ Φ(G,T), res_S α = ψ} 𝔤_α(T)`. -/
theorem pdWeightSpace_subtorusRes_eq_iSup {ψ : CharLattice k I_S} (hψ : ψ ≠ 0) :
    pdWeightSpace I_S hS ψ = ⨆ α ∈ rootSet I_T hT, ⨆ (_ : subtorusRes k I_T I_S hle α = ψ),
      pdWeightSpace I_T hT α := by
  classical
  have hsup : (⨆ α ∈ rootSet I_T hT, ⨆ (_ : subtorusRes k I_T I_S hle α = ψ),
      pdWeightSpace I_T hT α) = ⨆ α, ⨆ (_ : α ∈ rootSet I_T hT ∧ subtorusRes k I_T I_S hle α = ψ),
      pdWeightSpace I_T hT α :=
    by simp only [iSup_and]
  rw [hsup]
  ext D
  rw [mem_iSup_pdWeightSpace_iff, mem_pdWeightSpace_iff]
  constructor
  · intro hD α hα
    rw [← hD, torusWeightProj_torusWeightProj_subtorus I_T I_S hle hT hS]
    split_ifs with hres
    · have hα0 : α ≠ 0 := by
        rintro rfl
        exact hψ (by rw [← hres, map_zero])
      have hbot : pdWeightSpace I_T hT α = ⊥ := by
        by_contra hne
        exact hα ⟨⟨hα0, hne⟩, hres⟩
      have := torusWeightProj_mem_pdWeightSpace I_T hT α D
      rw [hbot] at this
      exact this
    · rfl
  · intro hD
    refine ext_torusWeightProj I_T hT fun α => ?_
    rw [torusWeightProj_torusWeightProj_subtorus I_T I_S hle hT hS]
    split_ifs with hres
    · rfl
    · exact (hD α fun h => hres h.2).symm

end Subtorus

/-! ### `J`-fixed vectors in `Lie Q_c` -/

/-- If `J ≤ C_G(S)(k)` and `c` factors through the torus `S`, then
`Lie(G)^J ∩ Lie Q_c ≤ ∑_{⟨χ, c⟩ > 0} Lie(G)^J ∩ 𝔤_χ(S)`. -/
theorem lieFixed_inf_lieUnipotent_le_iSup_pdWeightSpace [Algebra.FiniteType k A] (J : Subgroup (WithConv (A →ₐ[k] k)))
    (I_S : Ideal A) [I_S.IsHopfIdeal k] (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I_S c)
    (hJ : ∀ x ∈ J, KillsIdeal k A (centralizerIdeal k A I_S) x) :
    lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ≤
      ⨆ χ, ⨆ (_ : 0 < cocharLatticeOf I_S c hc χ), lieFixed J ⊓ pdWeightSpace I_S hS χ := by
  intro D hD
  obtain ⟨hJD, hU⟩ := Submodule.mem_inf.mp hD
  rw [pointDerivationKill_dynamicUnipotentIdeal_eq_iSup I_S hS c hc,
    mem_iSup_pdWeightSpace_iff] at hU
  obtain ⟨S, hS'⟩ := exists_finset_torusWeightProj_eq_zero I_S hS
  rw [← torusWeightProj_sum I_S hS hS' D]
  refine Submodule.sum_mem _ fun α _ => ?_
  by_cases hα : 0 < cocharLatticeOf I_S c hc α
  · refine Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα
      ⟨fun g hg => ?_, torusWeightProj_mem_pdWeightSpace I_S hS α D⟩)
    rw [← torusWeightProj_Ad I_S hS (hJ g hg), hJD g hg]
  · rw [hU α hα]
    exact Submodule.zero_mem _


/-! ### Dynamic weight spaces of cocharacters -/

section CocharWeights

section Restrict

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] (J : Ideal A) [J.IsHopfIdeal k]

/-- The weight spaces of a cocharacter `γ` of `G` through `K` on `Lie K` are those on `Lie G`. -/
lemma mem_dynWeightSpace_cocharRestrict (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hγ : CocharFactorsThrough J γ) {D : PointDerivation k (A ⧸ J)} {n : ℤ}
    (h : subgroupLieMap k J D ∈ dynWeightSpace γ n) :
    D ∈ dynWeightSpace (k := k) (A := A ⧸ J) (cocharRestrict J γ hγ) n := by
  rw [mem_dynWeightSpace_iff] at h ⊢
  refine PointDerivation.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have e : pdRestrict J D = subgroupLieMap k J D := PointDerivation.ext fun _ => rfl
  rw [pdWeightProj_cocharRestrict, e, h]
  rfl

end Restrict

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- A vector lies in the weight space of weight `n` iff all other weight projections vanish. -/
lemma mem_dynWeightSpace_iff_pdWeightProj_eq_zero [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (D : PointDerivation k A) :
    D ∈ dynWeightSpace c n ↔ ∀ m, m ≠ n → pdWeightProj c m D = 0 := by
  constructor
  · intro hD m hm
    rw [pdWeightProj_of_mem_dynWeightSpace hD m, ite_eq_right hm]
  · intro h
    rw [mem_dynWeightSpace_iff]
    have : pdWeightProj c n D - D = 0 := eq_zero_of_forall_pdWeightProj_eq_zero c fun m => by
      rw [map_sub, pdWeightProj_comp]
      by_cases hm : m = n
      · subst hm; simp
      · rw [ite_eq_right hm, h m hm, sub_zero]
    exact sub_eq_zero.mp this

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma mem_lieLevi_of_mem_dynWeightSpace_zero [Algebra.FiniteType k A]
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {D : PointDerivation k A}
    (hD : D ∈ dynWeightSpace γ 0) :
    D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A γ) := by
  rw [mem_pointDerivationKill_dynamicLevi_iff]
  exact (mem_dynWeightSpace_iff_pdWeightProj_eq_zero γ 0 D).mp hD

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma mem_lieUni_of_mem_dynWeightSpace_pos [Algebra.FiniteType k A]
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {D : PointDerivation k A} {n : ℤ}
    (hn : 0 < n) (hD : D ∈ dynWeightSpace γ n) :
    D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A γ) := by
  rw [mem_pointDerivationKill_dynamicUnipotent_iff]
  exact fun m hm => (mem_dynWeightSpace_iff_pdWeightProj_eq_zero γ n D).mp hD m (by omega)

omit [Algebra.FiniteType k A] [IsDomain A] in
lemma mem_dynWeightSpace_of_mem_pdWeightSpace [Algebra.FiniteType k A] (I : Ideal A)
    [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ)
    {χ : CharLattice k I} {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT χ) :
    D ∈ dynWeightSpace γ (cocharLatticeOf I γ hγ χ) := by
  rw [pdWeightSpace_eq_iInf_dynWeightSpace] at hD
  exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hD γ) hγ


/-! ### Weight spaces of `Ad` -/

omit [IsDomain A] in
/-- A point of a torus acts on a weight vector by a nonzero scalar. -/
lemma Ad_eq_smul_of_mem_pdWeightSpace [_root_.IsReduced A]
    (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {s : WithConv (A →ₐ[k] k)}
    (hs : KillsIdeal k A I s) {χ : CharLattice k I} {v : PointDerivation k A}
    (hvχ : v ∈ pdWeightSpace I hT χ) : ∃ c : k, c ≠ 0 ∧ Ad s v = c • v := by
  refine ⟨_, ?_, Ad_of_mem_pdWeightSpace I hT s hs hvχ⟩
  set f := torusPtChar I s hs
  have h1 : f (Multiplicative.ofAdd χ) * f (Multiplicative.ofAdd χ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  exact left_ne_zero_of_mul_eq_one h1


/-! ### No weight `p • χ` in a reductive subgroup (`p` odd) -/

section Parity

variable {I_S : Ideal A} [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]

omit [IsDomain A] in
/-- **Roots of a reductive subgroup are not divisible by an odd prime.** Let `G = Spec A` be any affine
algebraic group (possibly disconnected). Let `K = Spec (A ⧸ I_K)`
be connected reductive with maximal torus `S = Spec (A ⧸ I_S)` (`I_S` the preimage of the
maximal torus ideal `I'` of `A ⧸ I_K`). For `p` an odd prime and `χ ∈ X(S)` nonzero,
`Lie K ∩ Lie(G)_{p χ}(S) = 0`: a nonzero weight of `S` on `Lie K` is a root `β` of `K`, and
`⟨β, β^∨⟩ = 2` is not divisible by `p`. -/
theorem eq_zero_of_mem_pdWeightSpace_nsmul_of_isReductive (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (I_K : Ideal A) [I_K.IsHopfIdeal k] [IsDomain (A ⧸ I_K)]
    (hredK : IsReductive k ((Spec ↧(A ⧸ I_K)).asOver (Spec ↧k)))
    {I' : Ideal (A ⧸ I_K)} [I'.IsHopfIdeal k] [IsDomain ((A ⧸ I_K) ⧸ I')]
    (hI' : IsMaxTorusIdeal k (A ⧸ I_K) I') (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    (hSI : I'.comap (Ideal.Quotient.mk I_K) = I_S) {χ : CharLattice k I_S} (hχ : χ ≠ 0)
    {w : PointDerivation k A}
    (hw : w ∈ pointDerivationKill (k := k) I_K ⊓ pdWeightSpace I_S hS (p • χ)) : w = 0 := by
  classical
  have _ : Algebra.FiniteType k (A ⧸ I_K) := finiteType_quotient I_K
  obtain ⟨hwK, hwS⟩ := hw
  have hKS : I_K ≤ I_S := by
    rw [← hSI]; intro a ha
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact I'.zero_mem
  have hmem : ∀ a : A, Ideal.Quotient.mk I_K a ∈ I' → a ∈ I_S := fun a ha => by
    rw [← hSI]; exact ha
  obtain ⟨w', hw'⟩ : ∃ w', subgroupLieMap k I_K w' = w := ⟨_, subgroupLieMap_symm I_K w hwK⟩
  -- the weights of `S` on `w'` pair with restricted cocharacters through `p • χ`
  have hres : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (hγ : CocharFactorsThrough I_S γ) (hγK : CocharFactorsThrough I_K γ)
      (hγ' : CocharFactorsThrough (k := k) (A := A ⧸ I_K) I' (cocharRestrict I_K γ hγK))
      (β : CharLattice k I'),
      torusWeightProj I' hI'.isTorus β w' ≠ 0 →
      cocharLatticeOf (k := k) (A := A ⧸ I_K) I' (cocharRestrict I_K γ hγK) hγ' β =
        p * cocharLatticeOf I_S γ hγ χ := by
    intro γ hγ hγK hγ' β hβ
    have h1 := mem_dynWeightSpace_of_mem_pdWeightSpace I_S hS γ hγ hwS
    rw [← hw'] at h1
    have h2 := mem_dynWeightSpace_cocharRestrict I_K γ hγK h1
    rw [mem_dynWeightSpace_iff] at h2
    rw [← h2, torusWeightProj_pdWeightProj I' hI'.isTorus _ hγ'] at hβ
    split_ifs at hβ with h
    · rw [h, map_nsmul, nsmul_eq_mul]
    · exact absurd rfl hβ
  by_contra hw0
  have hw'0 : w' ≠ 0 := by
    rintro h; apply hw0; rw [← hw', h, map_zero]
  obtain ⟨β, hβ⟩ : ∃ β, torusWeightProj I' hI'.isTorus β w' ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hw'0 (ext_torusWeightProj I' hI'.isTorus fun β => by rw [hno β, map_zero])
  have hp2 : ¬ ((p : ℤ) ∣ 2) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hp.two_le
    omega
  by_cases hβ0 : β = 0
  · obtain ⟨y, hy⟩ := exists_cocharLattice_ne_zero I_S hS hχ
    obtain ⟨γ, hγ, rfl⟩ := exists_cocharLatticeOf_eq I_S hS y
    have hγK : CocharFactorsThrough I_K γ := fun a ha => hγ a (hKS ha)
    have h := hres γ hγ hγK (cocharFactorsThrough_cocharRestrict I' hmem hγ hγK) β hβ
    rw [hβ0, map_zero] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · exact hp.ne_zero (by exact_mod_cast h)
    · exact hy h
  · have hβroot : β ∈ rootSet I' hI'.isTorus := by
      refine ⟨hβ0, fun h => hβ ?_⟩
      have := torusWeightProj_mem_pdWeightSpace I' hI'.isTorus β w'
      rw [h] at this
      exact (Submodule.mem_bot k).mp this
    let P := reductiveRootDatum I' hredK hI'
    have h2 : (P.coroot ⟨β, hβroot⟩) β = 2 := P.root_coroot_two ⟨β, hβroot⟩
    obtain ⟨γ'', hγ'', hδ⟩ := exists_cocharLatticeOf_eq I' hI'.isTorus (P.coroot ⟨β, hβroot⟩)
    let γ := cocharOfQuotient I_K γ''
    have hγS : CocharFactorsThrough I_S γ :=
      cocharFactorsThrough_cocharOfQuotient I_K γ'' (fun a ha => by
        rw [← hSI] at ha; exact ha) hγ''
    have hγK : CocharFactorsThrough I_K γ := fun a ha => hγS a (hKS ha)
    have hγ' := cocharFactorsThrough_cocharRestrict I' hmem hγS hγK
    have h := hres γ hγS hγK hγ' β hβ
    rw [cocharLatticeOf_eq_of_eq (k := k) I' (cocharRestrict_cocharOfQuotient I_K γ'' hγK) hγ' hγ'', hδ,
      h2] at h
    exact hp2 ⟨_, h⟩

end Parity

end CocharWeights

/-! ### Roots of `C_G(S)` and weights of a maximal subtorus -/

section Group

/-- A cocharacter `γ` through the torus `T` takes the value `torusPoint ξ` at `lam`, where
`ξ α = lam ^ ⟨α, γ⟩`. -/
lemma exists_cocharEval_eq_torusPoint (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ) (lam : kˣ) :
    ∃ ξ : Multiplicative (CharLattice k I) →* k, cocharEval (k := k) γ lam = torusPoint I hT ξ ∧
      ∀ α, ξ (Multiplicative.ofAdd α) = (lam : k) ^ (cocharLatticeOf I γ hγ α) := by
  have hk : KillsIdeal k A I (cocharEval (k := k) γ lam) :=
    (cocharFactorsThrough_iff_forall_cocharEval I γ).1 hγ lam
  obtain ⟨ξ, hξ⟩ := exists_torusPoint I hT _ hk
  refine ⟨ξ, hξ, fun α => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
  have h1 := congrArg (fun x : WithConv (A →ₐ[k] k) => x.ofConv a) hξ
  rw [torusPoint_apply, torusChar_apply, ha, torusCharEquiv_groupLike, AddMonoidAlgebra.lift_single,
    cocharEval_apply, ← cocharQuot_mk I γ hγ, ha, cocharQuot_groupLike, laurentEvalT_single] at h1
  simpa using h1.symm

variable [Algebra.FiniteType k A] [IsDomain A]
variable {I_T I_S : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
  [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]

/-- A root of `L_G(c') = C_G(S)` (`c' ∈ Y(S)`) restricts trivially to `S`. -/
lemma subtorusRes_root_eq_zero_of_mem_leviRoots (hM : IsMaxTorusIdeal k A I_T)
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k))) (hle : I_T ≤ I_S)
    (c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc' : CocharFactorsThrough I_S c')
    (hcent : centralizerIdeal k A I_S = dynamicLeviIdeal k A c')
    {α : CharLattice k I_T} (hα : α ∈ rootSet I_T hM.isTorus)
    (hcα : cocharLatticeOf I_T c' (hc'.mono hle) α = 0) :
    subtorusRes k I_T I_S hle α = 0 := by
  classical
  have : Module.Free ℤ (CharLattice k I_S) := free_charLattice I_S hS
  by_contra hne
  let bs := Module.Free.chooseBasis ℤ (CharLattice k I_S)
  obtain ⟨j, hj⟩ : ∃ j, bs.repr (subtorusRes k I_T I_S hle α) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (bs.repr.injective (by ext j; simp [h j]))
  obtain ⟨γ, hγ, hγf⟩ := exists_cocharLatticeOf_eq I_S hS (bs.coord j).toAddMonoidHom
  have hval : cocharLatticeOf I_T γ (hγ.mono hle) α = bs.repr (subtorusRes k I_T I_S hle α) j := by
    rw [cocharLatticeOf_subtorusRes I_T I_S hle γ hγ, AddMonoidHom.comp_apply, hγf]
    simp
  have hone : ∀ lam : kˣ, (lam : k) ^ (cocharLatticeOf I_T γ (hγ.mono hle) α) = (lam : k) ^ (0 : ℤ) := by
    intro lam
    obtain ⟨ξ, hξ, hξα⟩ := exists_cocharEval_eq_torusPoint I_T hM.isTorus γ (hγ.mono hle) lam
    rw [← hξα, zpow_zero]
    refine eval_eq_one_of_commute I_T hM c' (hc'.mono hle) ξ (fun g hg => ?_) α hα hcα
    rw [← hξ]
    rw [← hcent] at hg
    have := (killsIdeal_centralizerIdeal_kPoints_iff k A I_S g).mp hg _
      ((cocharFactorsThrough_iff_forall_cocharEval I_S γ).1 hγ lam)
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  obtain ⟨s, hs⟩ := exists_units_zpow_ne (k := k) (fun h : cocharLatticeOf I_T γ (hγ.mono hle) α = 0 =>
    hj (hval ▸ h))
  exact hs (hone s)

/-- Let `S ≤ T` with `C_G(S) = L_G(c')` (`c' ∈ Y(S)`), `S` maximal in the sense that every
cocharacter central in `C_G(S)` lies in `Y(S)`. If `res_S x = 0` then a nonzero multiple of `x`
lies in the `ℤ`-span of `Φ₀ = {α ∈ Φ(G, T) | res_S α = 0}`. -/
theorem exists_nsmul_mem_span_rootsZero (hM : IsMaxTorusIdeal k A I_T)
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k))) (hle : I_T ≤ I_S)
    (c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc' : CocharFactorsThrough I_S c')
    (hcent : centralizerIdeal k A I_S = dynamicLeviIdeal k A c')
    (hmax : ∀ γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ lam : kˣ, ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (centralizerIdeal k A I_S) g →
        Commute g (cocharEval (k := k) γ lam)) → CocharFactorsThrough I_S γ)
    (x : CharLattice k I_T) (hx : subtorusRes k I_T I_S hle x = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ
      {α | α ∈ rootSet I_T hM.isTorus ∧ subtorusRes k I_T I_S hle α = 0} := by
  have : Module.Finite ℤ (CharLattice k I_T) := moduleFinite_charLattice I_T hM.isTorus
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hyN, hyx⟩ := exists_addMonoidHom_apply_ne_zero_of_forall_smul_not_mem _ x hcon
  obtain ⟨γ, hγ, hγy⟩ := exists_cocharLatticeOf_eq I_T hM.isTorus y
  have hγS : CocharFactorsThrough I_S γ := by
    refine hmax γ fun lam g hg => ?_
    obtain ⟨ξ, hξ, hξα⟩ := exists_cocharEval_eq_torusPoint I_T hM.isTorus γ hγ lam
    rw [hξ]
    rw [hcent] at hg
    refine (commute_of_eval_eq_one I_T hM c' (hc'.mono hle) ξ (fun α hα hcα => ?_) g hg).symm
    rw [hξα, hγy, hyN α (Submodule.subset_span
      ⟨hα, subtorusRes_root_eq_zero_of_mem_leviRoots hM hS hle c' hc' hcent hα hcα⟩), zpow_zero]
  apply hyx
  have h := cocharLatticeOf_subtorusRes I_T I_S hle γ hγS
  rw [← hγy, show cocharLatticeOf I_T γ hγ = cocharLatticeOf I_T γ (hγS.mono hle) from rfl, h,
    AddMonoidHom.comp_apply, hx, map_zero]

/-- The previous result, in terms of `P = reductiveRootDatum`. -/
theorem exists_nsmul_mem_span_rootsZero_reductiveRootDatum (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hM : IsMaxTorusIdeal k A I_T)
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k))) (hle : I_T ≤ I_S)
    (c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc' : CocharFactorsThrough I_S c')
    (hcent : centralizerIdeal k A I_S = dynamicLeviIdeal k A c')
    (hmax : ∀ γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ lam : kˣ, ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (centralizerIdeal k A I_S) g →
        Commute g (cocharEval (k := k) γ lam)) → CocharFactorsThrough I_S γ)
    (x : CharLattice k I_T) (hx : subtorusRes k I_T I_S hle x = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ ((reductiveRootDatum I_T hred hM).root ''
      {i | subtorusRes k I_T I_S hle ((reductiveRootDatum I_T hred hM).root i) = 0}) := by
  obtain ⟨n, hn, hmem⟩ := exists_nsmul_mem_span_rootsZero hM hS hle c' hc' hcent hmax x hx
  refine ⟨n, hn, ?_⟩
  convert hmem using 2
  ext α
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, hi⟩
  · rintro ⟨hα, h0⟩
    exact ⟨⟨α, hα⟩, h0, rfl⟩

/-! #### Dynamic weight spaces of a Levi subgroup -/

omit [IsDomain A] in
/-- For cocharacters `γ₁`, `c` through the torus `T`,
`Lie L_G(γ₁) ∩ Lie(G)_{c, n} = ⨁_{⟨α, γ₁⟩ = 0, ⟨α, c⟩ = n} 𝔤_α`. -/
theorem pointDerivationKill_dynamicLeviIdeal_inf_dynWeightSpace (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (γ₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hγ₁ : CocharFactorsThrough I γ₁) (hc : CocharFactorsThrough I c) (n : ℤ) :
    pointDerivationKill (k := k) (dynamicLeviIdeal k A γ₁) ⊓ dynWeightSpace c n =
      ⨆ α, ⨆ (_ : cocharLatticeOf I γ₁ hγ₁ α = 0 ∧ cocharLatticeOf I c hc α = n),
        pdWeightSpace I hT α := by
  ext D
  rw [Submodule.mem_inf, pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT γ₁ hγ₁,
    mem_iSup_pdWeightSpace_iff, mem_dynWeightSpace_iff_pdWeightProj_eq_zero,
    forall_pdWeightProj_eq_zero_iff I hT c hc (fun m => m ≠ n), mem_iSup_pdWeightSpace_iff]
  constructor
  · rintro ⟨h1, h2⟩ α hα
    by_cases e : cocharLatticeOf I γ₁ hγ₁ α = 0
    · exact h2 α fun e' => hα ⟨e, e'⟩
    · exact h1 α e
  · intro h
    exact ⟨fun α hα => h α fun e => hα e.1, fun α hα => h α fun e => hα e.2⟩

omit [IsDomain A] [IsDomain (A ⧸ I_T)] [IsDomain (A ⧸ I_S)] in
/-- The `S`-form: for `γ₁`, `c` through `S ≤ T`, the index set is
`{α | ⟨res_S α, γ₁⟩ = 0 ∧ ⟨res_S α, c⟩ = n}`. -/
theorem pointDerivationKill_dynamicLeviIdeal_inf_dynWeightSpace_subtorus
    (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k))) (hle : I_T ≤ I_S)
    (γ₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hγ₁ : CocharFactorsThrough I_S γ₁) (hc : CocharFactorsThrough I_S c) (n : ℤ) :
    pointDerivationKill (k := k) (dynamicLeviIdeal k A γ₁) ⊓ dynWeightSpace c n =
      ⨆ α, ⨆ (_ : cocharLatticeOf I_S γ₁ hγ₁ (subtorusRes k I_T I_S hle α) = 0 ∧
        cocharLatticeOf I_S c hc (subtorusRes k I_T I_S hle α) = n), pdWeightSpace I_T hT α := by
  rw [pointDerivationKill_dynamicLeviIdeal_inf_dynWeightSpace I_T hT γ₁ c (hγ₁.mono hle)
    (hc.mono hle) n, cocharLatticeOf_subtorusRes I_T I_S hle γ₁ hγ₁,
    cocharLatticeOf_subtorusRes I_T I_S hle c hc]
  rfl

end Group

end GroupScheme
end AlgebraicGeometry

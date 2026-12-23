/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.CompleteFlags

/-!
# Borel subgroups and conjugacy of maximal tori

The closed orbit lemma, Borel subgroups (`IsBorelIdeal`), their existence and conjugacy (`exists_borelIdeal_and_conjugate_le`,
`borelIdeals_conjugate`), and the conjugacy of maximal tori (`maximalTori_conjugate`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ## Closed Orbit Lemma, Borel Subgroups, and Conjugacy of Maximal Tori -/

section ClosedOrbits

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Every finitely generated Hopf algebra `A` over a field `k` admits a finite-dimensional
faithful comodule `ρ : Comodule k A (Fin n → k)` (`ρ.toAutHom` injective on `G(k)`). -/
theorem exists_faithful_fin_comodule {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (ρ : Comodule k A (Fin n → k)), Function.Injective ρ.toAutHom := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  have _ : Module.Finite k W.toSubmodule := hWfin
  have _ : Module.Free k W.toSubmodule := Module.Free.of_divisionRing k W.toSubmodule
  let b := Module.finBasis k W.toSubmodule
  let n := Module.finrank k W.toSubmodule
  let ρ : Comodule k A (Fin n → k) := subcomoduleCoords W b
  refine ⟨n, ρ, ?_⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  refine eq_one_of_toAutHom_eq_one_on_generating hS W hSW ?_
  apply LinearEquiv.ext; intro v
  apply Subtype.ext
  have h1 := subcomoduleCoords_toAutHom W b g (b.equivFun v)
  have hW_act : ((W.toComodule.toAutHom g v) : A) = (regularComodule k A).toAutHom g v.1 := by
    have hco := W.toComodule_coact v
    have hm : W.toSubmodule.subtype ∘ₗ (TensorProduct.rid k W.toSubmodule).toLinearMap ∘ₗ
          g.ofConv.toLinearMap.lTensor W.toSubmodule =
        (TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A ∘ₗ
          W.toSubmodule.subtype.rTensor A := by
      apply TensorProduct.ext'; intro u x; simp [TensorProduct.rid_tmul]
    have h2 := LinearMap.congr_fun hm (W.toComodule.coact v)
    simp only [LinearMap.comp_apply, hco] at h2
    exact h2
  rw [hW_act]
  have h2 : (ρ.toAutHom g) (b.equivFun v) = b.equivFun v := by rw [hg]; rfl
  rw [h2, LinearEquiv.symm_apply_apply] at h1
  exact h1.symm

omit [IsAlgClosed k] in
/-- For a comodule `ρ : Comodule k A (Fin m → k)` and a vector `v : Fin m → k`,
`orbitCoord ρ v i ∈ A` is the `i`-th coordinate function `g ↦ (ρ(g) v)_i`. -/
noncomputable def orbitCoord {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) (i : Fin m) : A :=
  ∑ j : Fin m, ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j * algebraMap k A (v j)

omit [IsAlgClosed k] in
lemma eval_orbitCoord {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) (g : WithConv (A →ₐ[k] k)) (i : Fin m) :
    g.ofConv (orbitCoord ρ v i) = ρ.toAutHom g v i := by
  rw [orbitCoord, map_sum]
  have hv : v = ∑ j : Fin m, v j • (Pi.basisFun k (Fin m) j) := by
    ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [hjl.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  conv_rhs => rw [hv, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, AlgHom.commutes, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  change g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) =
    (TensorProduct.rid k (Fin m → k))
      (g.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (Pi.basisFun k (Fin m) j))) i
  rw [ρ.coact_basis (Pi.basisFun k (Fin m)) j, map_sum, map_sum, Finset.sum_apply,
    Finset.sum_eq_single i]
  · simp [TensorProduct.rid_tmul]
  · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [IsAlgClosed k] in
/-- The `2 × 2`-minor ideal cutting out the line stabiliser `Stab_G([v])` in `Spec A`. -/
noncomputable def stabLineIdeal (A : Type u) [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) : Ideal A :=
  Ideal.span { a : A | ∃ i j : Fin m,
    a = orbitCoord ρ v i * algebraMap k A (v j) - orbitCoord ρ v j * algebraMap k A (v i) }

omit [IsAlgClosed k] in
lemma killsIdeal_stabLineIdeal_iff {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0)
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (stabLineIdeal A ρ v) g ↔ g ∈ stabLineSubgroup ρ v := by
  constructor
  · intro hg
    have hex : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    let c : k := ρ.toAutHom g v j₀ / v j₀
    have hmul : ∀ i : Fin m, ρ.toAutHom g v i = c * v i := fun i => by
      have h0 := hg _ (Ideal.subset_span ⟨i, j₀, rfl⟩)
      rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
        eval_orbitCoord, eval_orbitCoord, sub_eq_zero] at h0
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
      dsimp only [c]
      rw [div_mul_eq_mul_div, eq_div_iff hj₀]
      exact h0
    have hc : c ≠ 0 := fun hc0 => by
      have hgv0 : ρ.toAutHom g v = 0 := funext fun i => by rw [hmul i, hc0, zero_mul]; rfl
      exact hv ((ρ.toAutHom g).injective (hgv0.trans (map_zero _).symm))
    exact ⟨c, hc, funext hmul⟩
  · rintro ⟨c, _, hg⟩ a ha
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
    rintro _ ⟨i, j, rfl⟩
    rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      eval_orbitCoord, eval_orbitCoord, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring

omit [IsAlgClosed k] in
/-- The reduced Hopf ideal cutting out the line stabiliser `Stab_G([v])`. -/
noncomputable def stabLineHopfIdeal (A : Type u) [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) : Ideal A :=
  vanishingIdeal k A (stabLineSubgroup ρ v)

omit [IsAlgClosed k] in
instance isHopfIdeal_stabLineHopfIdeal {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) :
    (stabLineHopfIdeal A ρ v).IsHopfIdeal k :=
  isHopfIdeal_vanishingIdeal k A (stabLineSubgroup ρ v)

omit [IsAlgClosed k] in
instance isReduced_stabLineHopfIdeal {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) :
    _root_.IsReduced (A ⧸ stabLineHopfIdeal A ρ v) := by
  refine ⟨fun x ⟨r, hr⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
  rw [Ideal.Quotient.eq_zero_iff_mem]
  intro g hg
  have h1 := hr g hg
  rw [map_pow] at h1
  exact IsNilpotent.eq_zero ⟨r, h1⟩

omit [IsAlgClosed k] in
lemma killsIdeal_stabLineHopfIdeal_iff {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0)
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (stabLineHopfIdeal A ρ v) g ↔ g ∈ stabLineSubgroup ρ v := by
  constructor
  · intro hg
    rw [← killsIdeal_stabLineIdeal_iff ρ hv]
    intro a ha
    apply hg a
    intro h hh
    exact (killsIdeal_stabLineIdeal_iff ρ hv h).mpr hh a ha
  · intro hg a ha
    exact ha g hg

omit [IsAlgClosed k] in
/-- Localising a nontrivial finitely generated `k`-algebra at an element `f` cannot increase
`algDim` (assuming `Localization.Away f` is nontrivial). -/
lemma algDim_localisation_away_le {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (f : B) [Nontrivial (Localization.Away f)] :
    algDim (Localization.Away f) ≤ algDim B := by
  have _ : Nontrivial B := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : (0 : Localization.Away f) = 1 := by
      rw [← map_zero (algebraMap B (Localization.Away f)), h, map_one]
    exact zero_ne_one h1
  have _ : Algebra.FiniteType k (Localization.Away f) :=
    Algebra.FiniteType.trans (R := k) (S := B) (A := Localization.Away f) inferInstance inferInstance
  rw [← Nat.cast_le (α := WithBot ℕ∞), ← ringKrullDim_eq_algDim (k := k),
    ← ringKrullDim_eq_algDim (k := k)]
  let oIso := IsLocalization.orderIsoOfPrime (Submonoid.powers f) (Localization.Away f)
  let emb : PrimeSpectrum (Localization.Away f) → PrimeSpectrum B :=
    fun P => ⟨(oIso ⟨P.asIdeal, P.isPrime⟩).1, (oIso ⟨P.asIdeal, P.isPrime⟩).2.1⟩
  have hemb_strict : StrictMono emb := fun P Q hlt => by
    have hlt' : (⟨P.asIdeal, P.isPrime⟩ : {I : Ideal (Localization.Away f) // I.IsPrime}) <
        ⟨Q.asIdeal, Q.isPrime⟩ := hlt
    exact oIso.strictMono hlt'
  exact Order.krullDim_le_of_strictMono emb hemb_strict

/-- **Orbit Chart Dimension Identity**: if `orbitCoord ρ v i₀ ≠ 0` in the integral domain `A`,
then the affine chart subalgebra `R := (X_j ↦ w_j / w_{i₀}).range ⊆ A[1 / w_{i₀}]` satisfies
`algDim R + algDim (A ⧸ stabLineHopfIdeal A ρ v) = algDim A`. -/
theorem algDim_orbitChart_add_stabLine {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0)
    (i₀ : Fin m) (hwi₀ : orbitCoord ρ v i₀ ≠ 0) :
    let Aloc := Localization.Away (orbitCoord ρ v i₀)
    let chartHom : MvPolynomial (Fin m) k →ₐ[k] Aloc :=
      MvPolynomial.aeval fun j =>
        algebraMap A Aloc (orbitCoord ρ v j) * IsLocalization.Away.invSelf (orbitCoord ρ v i₀)
    algDim chartHom.range + algDim (A ⧸ stabLineHopfIdeal A ρ v) = algDim A := by
  classical
  intro Aloc chartHom
  have hAloc_dom : IsDomain Aloc :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hwi₀))
  have _ : Algebra.FiniteType k Aloc :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := Aloc) inferInstance inferInstance
  have hAloc_dim : algDim Aloc = algDim A := algDim_localisation_away (k := k) hwi₀
  let R := chartHom.range
  have _ : IsDomain R := Subalgebra.isDomain R
  have _ : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective chartHom.rangeRestrict chartHom.rangeRestrict_surjective
  -- Apply `fiber_dimension_generic` and `exists_basicOpen_subset_range_algHom` to `R.val : R →ₐ[k] Aloc`.
  obtain ⟨s, hs_ne, hfib⟩ := fiber_dimension_generic (k := k) R.val Subtype.val_injective
  obtain ⟨b, hb_ne, hopen⟩ := exists_basicOpen_subset_range_algHom (k := k) R.val Subtype.val_injective
  have hsb_ne : (s * b : R) ≠ 0 := mul_ne_zero hs_ne hb_ne
  have hsb_Aloc : ((s * b : R) : Aloc) ≠ 0 := fun h => hsb_ne (Subtype.ext h)
  -- Pick a `k`-point `x₀ : Aloc →ₐ[k] k` with `x₀ (s * b) ≠ 0` (by Nullstellensatz on `Aloc`).
  have hex_x0 : ∃ x₀ : Aloc →ₐ[k] k, x₀ ((s * b : R) : Aloc) ≠ 0 := by
    by_contra hall; push Not at hall
    have hnil : IsNilpotent ((s * b : R) : Aloc) :=
      isNilpotent_of_forall_algHom_eq_zero (k := k) hall
    exact hsb_Aloc hnil.eq_zero
  obtain ⟨x₀, hx₀⟩ := hex_x0
  let y₀ : R →ₐ[k] k := x₀.comp R.val
  have hy₀_s : y₀ s ≠ 0 := fun h => hx₀ (by
    change y₀ (s * b) = 0; rw [map_mul, h, zero_mul])
  obtain ⟨hIy₀_top, hdim_eq⟩ := hfib y₀ hy₀_s
  let Iy₀ : Ideal Aloc := Ideal.map R.val.toRingHom (RingHom.ker y₀.toRingHom)
  -- Recover `g₀ ∈ G(k)` from `x₀ : Aloc →ₐ[k] k`.
  let g₀ : WithConv (A →ₐ[k] k) := WithConv.toConv (x₀.comp (IsScalarTower.toAlgHom k A Aloc))
  have hg₀_wi₀ : g₀.ofConv (orbitCoord ρ v i₀) ≠ 0 := by
    intro h0
    have h1 : x₀ (algebraMap A Aloc (orbitCoord ρ v i₀) *
        IsLocalization.Away.invSelf (orbitCoord ρ v i₀)) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul] at h1
    have h2 : x₀ (algebraMap A Aloc (orbitCoord ρ v i₀)) = 0 := h0
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  -- Show `algDim (Aloc ⧸ Iy₀) = algDim (A ⧸ stabLineHopfIdeal A ρ v)` via left translation by `g₀`.
  have hfib_dim : algDim (Aloc ⧸ Iy₀) = algDim (A ⧸ stabLineHopfIdeal A ρ v) := by
    rw [← algDim_quotient_radical Iy₀]
    let f : A := leftTransAlgHom g₀ (orbitCoord ρ v i₀)
    have hf_one : (1 : WithConv (A →ₐ[k] k)).ofConv f ≠ 0 := by
      have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (k := k) (A := A) 1 g₀) (orbitCoord ρ v i₀)
      change (1 : WithConv (A →ₐ[k] k)).ofConv f = (g₀ * 1).ofConv (orbitCoord ρ v i₀) at h1
      rw [h1, mul_one]; exact hg₀_wi₀
    have hf_ne : f ≠ 0 := fun h => hf_one (by rw [h, map_zero])
    let Af := Localization.Away f
    have _ : IsDomain Af :=
      IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf_ne))
    have _ : Algebra.FiniteType k Af :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := Af) inferInstance inferInstance
    let toAf_alg : A →ₐ[k] Af := (IsScalarTower.toAlgHom k A Af).comp (leftTransAlgHom g₀)
    let toAf : Aloc →ₐ[k] Af :=
      IsLocalization.liftAlgHom (M := Submonoid.powers (orbitCoord ρ v i₀))
        (f := toAf_alg) (by
          rintro ⟨_, n, rfl⟩
          change IsUnit (algebraMap A Af (leftTransAlgHom g₀ (orbitCoord ρ v i₀ ^ n)))
          rw [map_pow]
          exact IsLocalization.map_units Af (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
    let toAloc_alg : A →ₐ[k] Aloc := (IsScalarTower.toAlgHom k A Aloc).comp (leftTransAlgHom g₀⁻¹)
    let toAloc : Af →ₐ[k] Aloc :=
      IsLocalization.liftAlgHom (M := Submonoid.powers f)
        (f := toAloc_alg) (by
          rintro ⟨_, n, rfl⟩
          have hcancel : leftTransAlgHom g₀⁻¹ f = orbitCoord ρ v i₀ := by
            change ((leftTransAlgHom g₀⁻¹).comp (leftTransAlgHom g₀)) (orbitCoord ρ v i₀) = _
            rw [← leftTransAlgHom_mul, mul_inv_cancel, leftTransAlgHom_one]; rfl
          change IsUnit (algebraMap A Aloc (leftTransAlgHom g₀⁻¹ (f ^ n)))
          rw [map_pow, hcancel]
          exact IsLocalization.map_units Aloc
            (⟨orbitCoord ρ v i₀ ^ n, n, rfl⟩ : Submonoid.powers (orbitCoord ρ v i₀)))
    let eLoc : Aloc ≃ₐ[k] Af := AlgEquiv.ofAlgHom toAf toAloc
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers f)
        apply AlgHom.ext; intro a
        change toAf (toAloc (algebraMap A Af a)) = algebraMap A Af a
        have h1 : toAloc (algebraMap A Af a) = algebraMap A Aloc (leftTransAlgHom g₀⁻¹ a) :=
          IsLocalization.lift_eq _ a
        have h2 : toAf (algebraMap A Aloc (leftTransAlgHom g₀⁻¹ a)) =
            algebraMap A Af (leftTransAlgHom g₀ (leftTransAlgHom g₀⁻¹ a)) :=
          IsLocalization.lift_eq _ _
        have hcomp : leftTransAlgHom g₀ (leftTransAlgHom g₀⁻¹ a) = a := by
          change ((leftTransAlgHom g₀).comp (leftTransAlgHom g₀⁻¹)) a = a
          rw [← leftTransAlgHom_mul, inv_mul_cancel, leftTransAlgHom_one]; rfl
        rw [h1, h2, hcomp])
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers (orbitCoord ρ v i₀))
        apply AlgHom.ext; intro a
        change toAloc (toAf (algebraMap A Aloc a)) = algebraMap A Aloc a
        have h1 : toAf (algebraMap A Aloc a) = algebraMap A Af (leftTransAlgHom g₀ a) :=
          IsLocalization.lift_eq _ a
        have h2 : toAloc (algebraMap A Af (leftTransAlgHom g₀ a)) =
            algebraMap A Aloc (leftTransAlgHom g₀⁻¹ (leftTransAlgHom g₀ a)) :=
          IsLocalization.lift_eq _ _
        have hcomp : leftTransAlgHom g₀⁻¹ (leftTransAlgHom g₀ a) = a := by
          change ((leftTransAlgHom g₀⁻¹).comp (leftTransAlgHom g₀)) a = a
          rw [← leftTransAlgHom_mul, mul_inv_cancel, leftTransAlgHom_one]; rfl
        rw [h1, h2, hcomp])
    -- Under `eLoc`, `Iy₀.radical` corresponds to `(stabLineHopfIdeal A ρ v).map (algebraMap A Af)`.
    let Iv : Ideal A := stabLineHopfIdeal A ρ v
    let Iv_f : Ideal Af := Ideal.map (algebraMap A Af) Iv
    have hIv_f_rad : Iv_f.IsRadical := by
      intro z ⟨r, hr⟩
      obtain ⟨a, s, hza⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) z
      have hspec : algebraMap A Af s.1 * z = algebraMap A Af a := by
        rw [← hza]; exact IsLocalization.mk'_spec' Af a s
      have hpow : algebraMap A Af (a ^ r) ∈ Iv_f := by
        have h1 : algebraMap A Af (s.1 ^ r) * z ^ r ∈ Iv_f := Iv_f.mul_mem_left _ hr
        have h2 : algebraMap A Af (s.1 ^ r) * z ^ r = algebraMap A Af (a ^ r) := by
          rw [map_pow, ← mul_pow, hspec, map_pow]
        rwa [h2] at h1
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Af] at hpow
      rcases hpow with ⟨⟨c_pair, t⟩, hcd⟩
      have hinj : Function.Injective (algebraMap A Af) :=
        IsLocalization.injective Af (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf_ne))
      have hta : t.1 * a ^ r ∈ Iv := by
        have hEq : algebraMap A Af (t.1 * a ^ r) = algebraMap A Af c_pair.1 := by
          rw [map_mul, mul_comm]; exact hcd
        rw [hinj hEq]; exact c_pair.2
      obtain ⟨d, hd⟩ := t.2
      have hfa : f ^ d * a ^ r ∈ Iv := by
        have hd' : f ^ d = t.1 := hd
        rw [hd']; exact hta
      have hfa_rad : f * a ∈ Iv := by
        have hpow_mem : (f * a) ^ (d + r) ∈ Iv := by
          rw [mul_pow, pow_add, pow_add]
          have : f ^ d * f ^ r * (a ^ d * a ^ r) = (f ^ r * a ^ d) * (f ^ d * a ^ r) := by ring
          rw [this]; exact Iv.mul_mem_left _ hfa
        have hnil : IsNilpotent (Ideal.Quotient.mk Iv (f * a)) := ⟨d + r, by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hpow_mem⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      have hmem_fa : algebraMap A Af (f * a) ∈ Iv_f := Ideal.mem_map_of_mem _ hfa_rad
      have hu_sf : IsUnit (algebraMap A Af (f * s.1)) := by
        rw [map_mul]
        exact (IsLocalization.map_units Af (⟨f, 1, pow_one f⟩ : Submonoid.powers f)).mul
          (IsLocalization.map_units Af s)
      obtain ⟨u, hu⟩ := hu_sf
      have hz_eq : z = (u⁻¹ : Afˣ).1 * algebraMap A Af (f * a) := by
        calc z = 1 * z := (one_mul z).symm
          _ = (u⁻¹ : Afˣ).1 * ((u : Af) * z) := by rw [← mul_assoc, Units.inv_mul]
          _ = (u⁻¹ : Afˣ).1 * algebraMap A Af (f * a) := by
            rw [hu, map_mul, map_mul, mul_assoc, hspec]
      rw [hz_eq]; exact Iv_f.mul_mem_left _ hmem_fa
    -- Check `Ideal.map eLoc.toRingHom Iy₀.radical = Iv_f` by comparing `k`-points via Nullstellensatz.
    have hmap_eq : Ideal.map eLoc.toRingHom Iy₀.radical = Iv_f := by
      have hmem_map : ∀ z : Af, z ∈ Ideal.map eLoc.toRingHom Iy₀.radical ↔ eLoc.symm z ∈ Iy₀.radical := fun z => by
        rw [Ideal.mem_map_iff_of_surjective eLoc.toRingHom eLoc.surjective]
        exact ⟨fun ⟨u, hu, heq⟩ => by
            rw [← heq]; change eLoc.symm (eLoc u) ∈ Iy₀.radical
            rw [eLoc.symm_apply_apply]; exact hu,
          fun hz => ⟨eLoc.symm z, hz, eLoc.apply_symm_apply z⟩⟩
      have hradL : (Ideal.map eLoc.toRingHom Iy₀.radical).IsRadical := by
        intro z ⟨r, hr⟩
        rw [hmem_map] at hr ⊢
        rw [map_pow] at hr
        exact Ideal.radical_idem Iy₀ ▸ (⟨r, hr⟩ : eLoc.symm z ∈ Iy₀.radical.radical)
      have hpts : ∀ (φ : Af →ₐ[k] k),
          (∀ z ∈ Ideal.map eLoc.toRingHom Iy₀.radical, φ z = 0) ↔ (∀ z ∈ Iv_f, φ z = 0) := by
        intro φ
        let h : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (IsScalarTower.toAlgHom k A Af))
        have hL_iff : (∀ z ∈ Ideal.map eLoc.toRingHom Iy₀.radical, φ z = 0) ↔
            (φ.comp eLoc.toAlgHom).comp R.val = y₀ := by
          constructor
          · intro hkill
            apply AlgHom.ext; intro r
            have hr_mem : (r : Aloc) - algebraMap k Aloc (y₀ r) ∈ Iy₀ := by
              have hker : r - algebraMap k R (y₀ r) ∈ RingHom.ker y₀.toRingHom := by
                change y₀ (r - algebraMap k R (y₀ r)) = 0
                rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
              exact Ideal.mem_map_of_mem _ hker
            have h0 := hkill (eLoc ((r : Aloc) - algebraMap k Aloc (y₀ r)))
              (Ideal.mem_map_of_mem _ (Ideal.le_radical hr_mem))
            rw [map_sub, AlgEquiv.commutes, map_sub, AlgHom.commutes,
              Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h0
            exact h0
          · intro hcomp z hz
            rw [hmem_map] at hz
            obtain ⟨r, hr⟩ := hz
            have h0 : (φ.comp eLoc.toAlgHom) (eLoc.symm z ^ r) = 0 := by
              refine Submodule.span_induction ?_ (map_zero _)
                (fun u₁ u₂ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
                (fun s u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hr
              rintro _ ⟨q, hq, rfl⟩
              change (φ.comp eLoc.toAlgHom) (R.val q) = 0
              have := AlgHom.congr_fun hcomp q
              exact this.trans hq
            rw [map_pow, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eLoc.apply_symm_apply] at h0
            exact IsNilpotent.eq_zero ⟨r, h0⟩
        have hR_iff : (∀ z ∈ Iv_f, φ z = 0) ↔ h ∈ stabLineSubgroup ρ v := by
          rw [← killsIdeal_stabLineHopfIdeal_iff ρ hv h]
          constructor
          · intro hkill a ha; exact hkill (algebraMap A Af a) (Ideal.mem_map_of_mem _ ha)
          · intro hkill z hz
            refine Submodule.span_induction ?_ (map_zero _)
              (fun u₁ u₂ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
              (fun s u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
            rintro _ ⟨a, ha, rfl⟩
            exact hkill a ha
        rw [hL_iff, hR_iff]
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv ((φ.comp eLoc.toAlgHom).comp (IsScalarTower.toAlgHom k A Aloc))
        have hg_eq : g = g₀ * h := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          change φ (eLoc (algebraMap A Aloc a)) = (g₀ * h).ofConv a
          have he : eLoc (algebraMap A Aloc a) = algebraMap A Af (leftTransAlgHom g₀ a) := by
            change toAf (algebraMap A Aloc a) = _
            exact IsLocalization.lift_eq _ a
          rw [he]
          exact AlgHom.congr_fun (comp_leftTransAlgHom (k := k) (A := A) h g₀) a
        have hg_wi₀ : g.ofConv (orbitCoord ρ v i₀) ≠ 0 := fun h0 => by
          have h1 : (φ.comp eLoc.toAlgHom) (algebraMap A Aloc (orbitCoord ρ v i₀) *
              IsLocalization.Away.invSelf (orbitCoord ρ v i₀)) = 1 := by
            rw [IsLocalization.Away.mul_invSelf, map_one]
          rw [map_mul] at h1
          have h2 : (φ.comp eLoc.toAlgHom) (algebraMap A Aloc (orbitCoord ρ v i₀)) = 0 := h0
          rw [h2, zero_mul] at h1; exact zero_ne_one h1
        have hchart_eval : ∀ (ψ : Aloc →ₐ[k] k) (q : WithConv (A →ₐ[k] k)),
            q = WithConv.toConv (ψ.comp (IsScalarTower.toAlgHom k A Aloc)) →
            q.ofConv (orbitCoord ρ v i₀) ≠ 0 →
            ∀ j : Fin m, ψ (chartHom (MvPolynomial.X j)) = ρ.toAutHom q v j / ρ.toAutHom q v i₀ := by
          intro ψ q hq hqi j
          have hx : chartHom (MvPolynomial.X j) =
              algebraMap A Aloc (orbitCoord ρ v j) * IsLocalization.Away.invSelf (orbitCoord ρ v i₀) :=
            MvPolynomial.aeval_X _ j
          rw [hx, map_mul]
          have hinv : ψ (IsLocalization.Away.invSelf (orbitCoord ρ v i₀)) =
              (ψ (algebraMap A Aloc (orbitCoord ρ v i₀)))⁻¹ := by
            apply eq_inv_of_mul_eq_one_right
            rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
          rw [hinv, ← div_eq_mul_inv]
          have hq_ev : ∀ l : Fin m, ψ (algebraMap A Aloc (orbitCoord ρ v l)) = ρ.toAutHom q v l := fun l => by
            rw [← eval_orbitCoord, hq]; rfl
          rw [hq_ev j, hq_ev i₀]
        constructor
        · intro hcomp
          have hrat : ∀ j : Fin m, ρ.toAutHom g v j / ρ.toAutHom g v i₀ =
              ρ.toAutHom g₀ v j / ρ.toAutHom g₀ v i₀ := fun j => by
            have h1 := AlgHom.congr_fun hcomp ⟨chartHom (MvPolynomial.X j), ⟨MvPolynomial.X j, rfl⟩⟩
            change (φ.comp eLoc.toAlgHom) (chartHom (MvPolynomial.X j)) = x₀ (chartHom (MvPolynomial.X j)) at h1
            rw [hchart_eval (φ.comp eLoc.toAlgHom) g rfl hg_wi₀ j,
              hchart_eval x₀ g₀ rfl hg₀_wi₀ j] at h1
            exact h1
          let c : k := ρ.toAutHom g v i₀ / ρ.toAutHom g₀ v i₀
          have hc : c ≠ 0 := div_ne_zero (by rwa [← eval_orbitCoord]) (by rwa [← eval_orbitCoord])
          have hgv : ρ.toAutHom g v = c • ρ.toAutHom g₀ v := by
            ext j
            rw [Pi.smul_apply, smul_eq_mul]
            have h1 := hrat j
            have hgi : ρ.toAutHom g v i₀ ≠ 0 := by rwa [← eval_orbitCoord]
            have hg0i : ρ.toAutHom g₀ v i₀ ≠ 0 := by rwa [← eval_orbitCoord]
            dsimp only [c]
            have h2 : ρ.toAutHom g v j = (ρ.toAutHom g₀ v j / ρ.toAutHom g₀ v i₀) * ρ.toAutHom g v i₀ :=
              (div_eq_iff hgi).mp h1
            rw [h2]; ring
          refine ⟨c, hc, ?_⟩
          have hgh : ρ.toAutHom g₀ (ρ.toAutHom h v) = ρ.toAutHom g v := by
            rw [hg_eq, map_mul]; rfl
          rw [hgv] at hgh
          apply (ρ.toAutHom g₀).injective
          rw [map_smul]; exact hgh
        · rintro ⟨c, hc, hh⟩
          apply AlgHom.ext
          rintro ⟨_, p, rfl⟩
          change ((φ.comp eLoc.toAlgHom).comp chartHom) p = (x₀.comp chartHom) p
          suffices heq : (φ.comp eLoc.toAlgHom).comp chartHom = x₀.comp chartHom by
            exact AlgHom.congr_fun heq p
          apply MvPolynomial.algHom_ext; intro j
          change (φ.comp eLoc.toAlgHom) (chartHom (MvPolynomial.X j)) = x₀ (chartHom (MvPolynomial.X j))
          rw [hchart_eval (φ.comp eLoc.toAlgHom) g rfl hg_wi₀ j,
            hchart_eval x₀ g₀ rfl hg₀_wi₀ j]
          have hgv : ρ.toAutHom g v = c • ρ.toAutHom g₀ v := by
            rw [hg_eq, map_mul]; change ρ.toAutHom g₀ (ρ.toAutHom h v) = _; rw [hh, map_smul]
          rw [hgv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc]
      apply le_antisymm
      · intro z hz
        have _ : Algebra.FiniteType k (Af ⧸ Iv_f) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iv_f) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk Iv_f z) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
          let φ : Af →ₐ[k] k := ψ.comp (Ideal.Quotient.mkₐ k Iv_f)
          have hφ_R : ∀ w ∈ Iv_f, φ w = 0 := fun w hw => by
            change ψ (Ideal.Quotient.mk Iv_f w) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
          exact ((hpts φ).mpr hφ_R) z hz
        obtain ⟨r, hr⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
        exact hIv_f_rad ⟨r, hr⟩
      · intro z hz
        let IL := Ideal.map eLoc.toRingHom Iy₀.radical
        have _ : Algebra.FiniteType k (Af ⧸ IL) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IL) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk IL z) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
          let φ : Af →ₐ[k] k := ψ.comp (Ideal.Quotient.mkₐ k IL)
          have hφ_L : ∀ w ∈ IL, φ w = 0 := fun w hw => by
            change ψ (Ideal.Quotient.mk IL w) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
          exact ((hpts φ).mp hφ_L) z hz
        obtain ⟨r, hr⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
        exact hradL ⟨r, hr⟩
    let eQ₁ : (Aloc ⧸ Iy₀.radical) ≃+* (Af ⧸ Iv_f) :=
      Ideal.quotientEquiv Iy₀.radical Iv_f eLoc.toRingEquiv (by
        rw [← hmap_eq]; rfl)
    let fQ : A ⧸ Iv := Ideal.Quotient.mk Iv f
    let Qf := Localization.Away fQ
    let mkQf : A →+* Qf := (algebraMap (A ⧸ Iv) Qf).comp (Ideal.Quotient.mk Iv)
    let toQf_Af : Af →+* Qf := IsLocalization.lift (M := Submonoid.powers f) (g := mkQf) (by
      rintro ⟨_, n, rfl⟩
      change IsUnit (algebraMap (A ⧸ Iv) Qf (fQ ^ n))
      exact IsLocalization.map_units Qf (⟨fQ ^ n, n, rfl⟩ : Submonoid.powers fQ))
    let toQf : (Af ⧸ Iv_f) →+* Qf := Ideal.Quotient.lift Iv_f toQf_Af (fun z hz => by
      refine Submodule.span_induction ?_ (map_zero _)
        (fun u₁ u₂ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
        (fun s u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
      rintro _ ⟨a, ha, rfl⟩
      change toQf_Af (algebraMap A Af a) = 0
      rw [IsLocalization.lift_eq]
      change algebraMap (A ⧸ Iv) Qf (Ideal.Quotient.mk Iv a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])
    let mkAfQ : (A ⧸ Iv) →+* (Af ⧸ Iv_f) :=
      Ideal.Quotient.lift Iv ((Ideal.Quotient.mk Iv_f).comp (algebraMap A Af)) (fun a ha => by
        change Ideal.Quotient.mk Iv_f (algebraMap A Af a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
    let fromQf : Qf →+* (Af ⧸ Iv_f) := IsLocalization.lift (M := Submonoid.powers fQ) (g := mkAfQ) (by
      rintro ⟨_, n, rfl⟩
      change IsUnit (Ideal.Quotient.mk Iv_f (algebraMap A Af (f ^ n)))
      exact (IsLocalization.map_units Af (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)).map (Ideal.Quotient.mk Iv_f))
    let eQ₂ : (Af ⧸ Iv_f) ≃+* Qf := RingEquiv.ofRingHom toQf fromQf
      (by
        apply IsLocalization.ringHom_ext (Submonoid.powers fQ)
        apply Ideal.Quotient.ringHom_ext
        ext a
        change toQf (fromQf (algebraMap (A ⧸ Iv) Qf (Ideal.Quotient.mk Iv a))) =
          algebraMap (A ⧸ Iv) Qf (Ideal.Quotient.mk Iv a)
        simp only [fromQf, IsLocalization.lift_eq, mkAfQ, Ideal.Quotient.lift_mk, RingHom.comp_apply,
          toQf, toQf_Af, mkQf])
      (by
        apply Ideal.Quotient.ringHom_ext
        apply IsLocalization.ringHom_ext (Submonoid.powers f)
        ext a
        change fromQf (toQf (Ideal.Quotient.mk Iv_f (algebraMap A Af a))) =
          Ideal.Quotient.mk Iv_f (algebraMap A Af a)
        simp only [toQf, Ideal.Quotient.lift_mk, toQf_Af, IsLocalization.lift_eq, RingHom.comp_apply,
          fromQf, mkQf, mkAfQ])
    rw [algDim_eq_of_ringEquiv (eQ₁.trans eQ₂)]
    have _ : Algebra.FiniteType k (A ⧸ Iv) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iv) Ideal.Quotient.mk_surjective
    let ev1Q : (A ⧸ Iv) →ₐ[k] k :=
      Ideal.Quotient.liftₐ Iv (1 : WithConv (A →ₐ[k] k)).ofConv (fun a ha => ha 1 (stabLineSubgroup ρ v).one_mem)
    have hev1_fQ : ev1Q fQ ≠ 0 := hf_one
    let ev1Qf : Qf →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers fQ) (f := ev1Q) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hev1_fQ))
    have _ : Nontrivial Qf := ⟨⟨0, 1, fun h => zero_ne_one (by
      have := congrArg ev1Qf h; rwa [map_zero, map_one] at this)⟩⟩
    have hle : algDim Qf ≤ algDim (A ⧸ Iv) := algDim_localisation_away_le (k := k) fQ
    let I0 := identityComponentIdeal k (A ⧸ Iv)
    let Q₀ := (A ⧸ Iv) ⧸ I0
    have _ : IsDomain Q₀ := isDomain_quotient_identityComponentIdeal k (A ⧸ Iv)
    have _ : Algebra.FiniteType k Q₀ :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I0) Ideal.Quotient.mk_surjective
    have hQ₀_dim : algDim Q₀ = algDim (A ⧸ Iv) :=
      algDim_quotient_identityComponentIdeal (k := k) (A := A ⧸ Iv)
    let fQ₀ : Q₀ := Ideal.Quotient.mk I0 fQ
    have hfQ₀_ne : fQ₀ ≠ 0 := fun h0 => by
      have hmem : fQ ∈ I0 := Ideal.Quotient.eq_zero_iff_mem.mp h0
      have h1_counit : ev1Q = Bialgebra.counitAlgHom k (A ⧸ Iv) := by
        apply AlgHom.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) (Ideal.Quotient.mk Iv a)
        rw [Bialgebra.Quotient.counit_mk]
      have h0' : ev1Q fQ = 0 := by
        rw [h1_counit]
        exact Submodule.IsCoideal.counit_eq_zero (I := I0.restrictScalars k) hmem
      exact hev1_fQ h0'
    let Q₀f := Localization.Away fQ₀
    have hQ₀f_dim : algDim Q₀f = algDim Q₀ := algDim_localisation_away (k := k) hfQ₀_ne
    let projLoc : Qf →ₐ[k] Q₀f :=
      IsLocalization.liftAlgHom (M := Submonoid.powers fQ)
        (f := (IsScalarTower.toAlgHom k Q₀ Q₀f).comp (Ideal.Quotient.mkₐ k I0)) (by
          rintro ⟨_, n, rfl⟩
          change IsUnit (algebraMap Q₀ Q₀f (fQ₀ ^ n))
          exact IsLocalization.map_units Q₀f (⟨fQ₀ ^ n, n, rfl⟩ : Submonoid.powers fQ₀))
    have hproj_surj : Function.Surjective projLoc := by
      intro z
      obtain ⟨q, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers fQ₀) z
      obtain ⟨n, hn⟩ := s.2
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      let sQ : Submonoid.powers fQ := ⟨fQ ^ n, n, rfl⟩
      refine ⟨IsLocalization.mk' Qf x sQ, ?_⟩
      apply (IsLocalization.map_units Q₀f s).mul_left_cancel
      have h1 : algebraMap Q₀ Q₀f s.1 = projLoc (algebraMap (A ⧸ Iv) Qf sQ.1) := by
        rw [← hn]
        change algebraMap Q₀ Q₀f (fQ₀ ^ n) = projLoc (algebraMap (A ⧸ Iv) Qf (fQ ^ n))
        simp only [projLoc, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, map_pow]; rfl
      rw [h1, ← map_mul, IsLocalization.mk'_spec', IsLocalization.liftAlgHom_apply,
        IsLocalization.lift_eq]
      change algebraMap Q₀ Q₀f (Ideal.Quotient.mk I0 x) = _
      rw [← h1, IsLocalization.mk'_spec']
    have hge : algDim Q₀f ≤ algDim Qf := by
      let eQuot := Ideal.quotientKerAlgEquivOfSurjective (f := projLoc) hproj_surj
      have _ : Algebra.FiniteType k Qf :=
        Algebra.FiniteType.trans (R := k) (S := A ⧸ Iv) (A := Qf) inferInstance inferInstance
      have _ : IsDomain Q₀f :=
        IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hfQ₀_ne))
      have hker_ne_top : RingHom.ker projLoc.toRingHom ≠ ⊤ := by
        intro htop
        have h1 : (1 : Qf) ∈ RingHom.ker projLoc.toRingHom := htop ▸ Submodule.mem_top
        simp only [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
      rw [← algDim_eq_of_ringEquiv eQuot.toRingEquiv]
      exact algDim_quotient_le (k := k) (RingHom.ker projLoc.toRingHom) hker_ne_top
    exact le_antisymm hle (hQ₀_dim ▸ hQ₀f_dim ▸ hge)
  dsimp only [R, Iy₀] at hdim_eq hfib_dim
  omega

/-- **Maximal-Stabiliser Orbit Closedness**: if `v₀ ∈ Z` maximises stabiliser dimension
`algDim (A ⧸ stabLineHopfIdeal A ρ v)` among all points of a `G(k)`-invariant projective
Zariski-closed cone `Z`, then the orbit cone of `v₀` is itself projective Zariski-closed
(`IsProjectiveClosed O`). -/
theorem orbit_isProjectiveClosed_of_max_stabLine {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k))
    {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z)
    {v₀ : Fin m → k} (hv₀_Z : v₀ ∈ Z)
    (hv₀_max : ∀ w ∈ Z, algDim (A ⧸ stabLineHopfIdeal A ρ w) ≤
      algDim (A ⧸ stabLineHopfIdeal A ρ v₀)) :
    let O : Set (Fin m → k) :=
      { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g v₀ }
    IsProjectiveClosed O ∧ O ⊆ Z ∧
    (∀ (g : WithConv (A →ₐ[k] k)) (u : Fin m → k), u ∈ O → ρ.toAutHom g u ∈ O) := by
  classical
  let O : Set (Fin m → k) :=
    { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g v₀ }
  have hO_sub : O ⊆ Z := by
    rintro u ⟨c, g, hc, rfl⟩
    exact hZ.smul_mem c hc _ (hZ_inv g v₀ hv₀_Z)
  have hO_inv : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin m → k), u ∈ O → ρ.toAutHom g u ∈ O := by
    rintro g u ⟨c, h, hc, rfl⟩
    refine ⟨c, g * h, hc, ?_⟩
    rw [map_smul]; congr 1; rw [map_mul]; rfl
  let F : Set (MvPolynomial (Fin m) k) := { p | ∀ u ∈ O, MvPolynomial.eval u p = 0 }
  have hO_closed : IsProjectiveClosed O := by
    refine ⟨⟨v₀, 1, 1, one_ne_zero, by rw [map_one, one_smul]; rfl⟩,
      fun u hu => hZ.ne_zero u (hO_sub hu),
      by rintro c hc u ⟨c', g, hc', rfl⟩; exact ⟨c * c', g, mul_ne_zero hc hc', by rw [smul_smul]⟩,
      ⟨F, fun w hw0 => ⟨fun hwO p hp => hp w hwO, fun hwall => ?_⟩⟩⟩
    -- Prove `w ∈ O` by contradiction.
    by_contra hw_notO
    -- First note `w ∈ Z` (since every polynomial cutting out `Z` lies in `F`).
    have hw_Z : w ∈ Z := by
      obtain ⟨FZ, hFZ⟩ := hZ.exists_polys
      rw [hFZ w hw0]
      intro p hp
      exact hwall p (fun u hu => (hFZ u (hZ.ne_zero u (hO_sub hu))).mp (hO_sub hu) p hp)
    -- Also every `G(k)`-translate of `w` satisfies `hwall` (hence lies in `Obar \ O`).
    have hw_orb_bar : ∀ (g : WithConv (A →ₐ[k] k)) (p : MvPolynomial (Fin m) k),
        p ∈ F → MvPolynomial.eval (ρ.toAutHom g w) p = 0 := by
      intro g p hp
      let linPoly : Fin m → MvPolynomial (Fin m) k := fun i =>
        ∑ j : Fin m, MvPolynomial.C (g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)) * MvPolynomial.X j
      have hlin_eval : ∀ (u : Fin m → k) (i : Fin m),
          MvPolynomial.eval u (linPoly i) = ρ.toAutHom g u i := fun u i => by
        dsimp only [linPoly]
        rw [map_sum]
        have hu : u = ∑ j : Fin m, u j • (Pi.basisFun k (Fin m) j) := by
          ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
          · simp
          · intro j _ hjl; simp [hjl.symm]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        conv_rhs => rw [hu, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, Pi.smul_apply, smul_eq_mul,
          mul_comm]
        congr 1
        change g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) =
          (TensorProduct.rid k (Fin m → k))
            (g.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (Pi.basisFun k (Fin m) j))) i
        rw [ρ.coact_basis (Pi.basisFun k (Fin m)) j, map_sum, map_sum, Finset.sum_apply,
          Finset.sum_eq_single i]
        · simp [TensorProduct.rid_tmul]
        · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      let p' : MvPolynomial (Fin m) k := MvPolynomial.aeval linPoly p
      have hp'_eval : ∀ u : Fin m → k, MvPolynomial.eval u p' = MvPolynomial.eval (ρ.toAutHom g u) p := by
        intro u
        have hcomp : (MvPolynomial.aeval u).comp (MvPolynomial.aeval linPoly) =
            MvPolynomial.aeval (ρ.toAutHom g u) := by
          apply MvPolynomial.algHom_ext; intro i
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
          exact hlin_eval u i
        exact AlgHom.congr_fun hcomp p
      rw [← hp'_eval w]
      exact hwall p' (fun u hu => by rw [hp'_eval u]; exact hp _ (hO_inv g u hu))
    have hw_orb_notO : ∀ g : WithConv (A →ₐ[k] k), ρ.toAutHom g w ∉ O := fun g hmem => by
      have := hO_inv g⁻¹ _ hmem
      have hback : ρ.toAutHom g⁻¹ (ρ.toAutHom g w) = w := by
        change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) w = w
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hback] at this; exact hw_notO this
    -- Pick a coordinate `i₀ : Fin m` with `w i₀ ≠ 0`.
    have hex_i0 : ∃ i₀ : Fin m, w i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    obtain ⟨i₀, hwi₀_ne⟩ := hex_i0
    -- `orbitCoord ρ v₀ i₀ ≠ 0` (otherwise `X i₀ ∈ F`, contradicting `w i₀ ≠ 0`).
    have hv₀_coord_ne : orbitCoord ρ v₀ i₀ ≠ 0 := by
      intro h0
      have hX_mem : MvPolynomial.X i₀ ∈ F := by
        rintro u ⟨c, g, _, rfl⟩
        rw [MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, ← eval_orbitCoord, h0, map_zero, mul_zero]
      exact hwi₀_ne (by simpa using hwall (MvPolynomial.X i₀) hX_mem)
    -- `orbitCoord ρ w i₀ ≠ 0` (since at `g = 1`, its value is `w i₀ ≠ 0`).
    have hw_coord_ne : orbitCoord ρ w i₀ ≠ 0 := fun h0 => by
      have h1 := eval_orbitCoord ρ w (1 : WithConv (A →ₐ[k] k)) i₀
      rw [h0, map_zero, map_one] at h1; exact hwi₀_ne h1.symm
    -- Set up the two affine orbit charts `R_v₀ ⊆ A[1 / w_{v₀, i₀}]` and `R_w ⊆ A[1 / w_{w, i₀}]`.
    let Aloc_v := Localization.Away (orbitCoord ρ v₀ i₀)
    let chart_v : MvPolynomial (Fin m) k →ₐ[k] Aloc_v :=
      MvPolynomial.aeval fun j =>
        algebraMap A Aloc_v (orbitCoord ρ v₀ j) * IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)
    let Rv := chart_v.range
    have _ : IsDomain Aloc_v :=
      IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hv₀_coord_ne))
    have _ : Algebra.FiniteType k Aloc_v :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := Aloc_v) inferInstance inferInstance
    have _ : IsDomain Rv := Subalgebra.isDomain Rv
    have _ : Algebra.FiniteType k Rv :=
      Algebra.FiniteType.of_surjective chart_v.rangeRestrict chart_v.rangeRestrict_surjective
    -- Basic open `D(h) ⊆ Spec Rv` contained in the image of `Spec Aloc_v → Spec Rv`.
    obtain ⟨hR, hhR_ne, hopen⟩ := exists_basicOpen_subset_range_algHom (k := k) Rv.val Subtype.val_injective
    -- Homogenisation helper: for any `p ∈ ker chart_v`, `(X i₀)^(totalDegree p + 1) · p(X / X i₀) ∈ F`.
    have hker_vanish : ∀ (p : MvPolynomial (Fin m) k), chart_v p = 0 →
        ∀ (u : Fin m → k), (∀ q ∈ F, MvPolynomial.eval u q = 0) → u i₀ ≠ 0 →
        MvPolynomial.eval (fun j => u j / u i₀) p = 0 := by
      intro p hp u huF hui0
      let D : ℕ := p.totalDegree + 1
      let phom : MvPolynomial (Fin m) k :=
        ∑ α ∈ p.support, MvPolynomial.C (p.coeff α) *
          (∏ j : Fin m, (MvPolynomial.X j) ^ (α j)) *
          (MvPolynomial.X i₀) ^ (D - α.sum fun _ e => e)
      have hphom_eval : ∀ z : Fin m → k, z i₀ ≠ 0 →
          MvPolynomial.eval z phom = (z i₀) ^ D * MvPolynomial.eval (fun j => z j / z i₀) p := by
        intro z hzi0
        dsimp only [phom]
        rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hdeg_le : (α.sum fun _ e => e) ≤ D := by
          have hle : (α.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
          omega
        simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X,
          div_pow, Finset.prod_div_distrib]
        have hprod_pow : (∏ j : Fin m, (z i₀) ^ (α j)) = (z i₀) ^ (α.sum fun _ e => e) := by
          rw [Finset.prod_pow_eq_pow_sum]; congr 1
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [hprod_pow]
        have hpow_split : (z i₀) ^ D = (z i₀) ^ (D - α.sum fun _ e => e) * (z i₀) ^ (α.sum fun _ e => e) := by
          rw [← pow_add, Nat.sub_add_cancel hdeg_le]
        have hne : (z i₀) ^ (α.sum fun _ e => e) ≠ 0 := pow_ne_zero _ hzi0
        rw [hpow_split]; field_simp [hne]
      have hphom_mem : phom ∈ F := by
        rintro z ⟨c, g, hc, rfl⟩
        by_cases hzi0 : (c • ρ.toAutHom g v₀) i₀ = 0
        · -- Since `D = totalDegree p + 1`, every term in `phom` has positive exponent in `X i₀`.
          dsimp only [phom]
          rw [map_sum]
          refine Finset.sum_eq_zero fun α hα => ?_
          have hpos : 1 ≤ D - α.sum fun _ e => e := by
            have hle : (α.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
            omega
          simp only [map_mul, map_pow, MvPolynomial.eval_X, hzi0, zero_pow (by omega : D - α.sum (fun _ e => e) ≠ 0),
            mul_zero]
        · rw [hphom_eval _ hzi0]
          -- Show `eval (fun j => (c • ρ(g) v₀) j / (c • ρ(g) v₀) i₀) p = 0` from `chart_v p = 0`.
          have hgi0 : g.ofConv (orbitCoord ρ v₀ i₀) ≠ 0 := by
            rw [eval_orbitCoord]; intro h0; apply hzi0; simp [h0]
          let xg : Aloc_v →ₐ[k] k :=
            IsLocalization.liftAlgHom (M := Submonoid.powers (orbitCoord ρ v₀ i₀)) (f := g.ofConv) (by
              rintro ⟨_, n, rfl⟩; rw [map_pow]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hgi0))
          have hcomp : xg.comp chart_v = MvPolynomial.aeval (fun j => (c • ρ.toAutHom g v₀) j / (c • ρ.toAutHom g v₀) i₀) := by
            apply MvPolynomial.algHom_ext; intro j
            simp only [AlgHom.comp_apply, chart_v, MvPolynomial.aeval_X, map_mul]
            have hinv : xg (IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)) =
                (xg (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀)))⁻¹ := by
              apply eq_inv_of_mul_eq_one_right
              rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
            rw [hinv, ← div_eq_mul_inv]
            have hev : ∀ l : Fin m, xg (algebraMap A Aloc_v (orbitCoord ρ v₀ l)) = ρ.toAutHom g v₀ l := fun l => by
              simp only [xg, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
              exact eval_orbitCoord ρ v₀ g l
            rw [hev j, hev i₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              mul_div_mul_left _ _ hc]
          have hval := AlgHom.congr_fun hcomp p
          simp only [AlgHom.comp_apply, hp, map_zero] at hval
          change _ * (MvPolynomial.aeval (fun j => (c • ρ.toAutHom g v₀) j / (c • ρ.toAutHom g v₀) i₀) p) = 0
          rw [← hval, mul_zero]
      have h0 := huF phom hphom_mem
      rw [hphom_eval u hui0] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero D hui0)
    -- Every `g ∈ G(k)` with `(ρ(g) w) i₀ ≠ 0` gives `ev_{ρ(g) w} : Rv →ₐ[k] k` which MUST kill `hR`.
    obtain ⟨p_h, hp_h⟩ := hR.2
    have hph_vanish : ∀ g : WithConv (A →ₐ[k] k), (ρ.toAutHom g w) i₀ ≠ 0 →
        MvPolynomial.eval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀) p_h = 0 := by
      intro g hgi0
      let evG_poly : MvPolynomial (Fin m) k →ₐ[k] k :=
        MvPolynomial.aeval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀)
      have hker_le : RingHom.ker chart_v.rangeRestrict.toRingHom ≤ RingHom.ker evG_poly.toRingHom :=
        fun p hp => hker_vanish p (congrArg Subtype.val hp) (ρ.toAutHom g w) (hw_orb_bar g) hgi0
      let eRv := Ideal.quotientKerAlgEquivOfSurjective (f := chart_v.rangeRestrict) chart_v.rangeRestrict_surjective
      let evG : Rv →ₐ[k] k :=
        (Ideal.Quotient.liftₐ (RingHom.ker chart_v.rangeRestrict.toRingHom) evG_poly hker_le).comp
          eRv.symm.toAlgHom
      have hevG_apply : ∀ p : MvPolynomial (Fin m) k, evG (chart_v.rangeRestrict p) = evG_poly p := fun p => by
        have hsymm : eRv.symm (chart_v.rangeRestrict p) = Ideal.Quotient.mk _ p :=
          eRv.symm_apply_eq.mpr rfl
        change (Ideal.Quotient.liftₐ (RingHom.ker chart_v.rangeRestrict.toRingHom) evG_poly hker_le)
          (eRv.symm (chart_v.rangeRestrict p)) = _
        rw [hsymm]; rfl
      by_contra hne0
      have hhR_ne0 : evG hR ≠ 0 := by
        have : chart_v.rangeRestrict p_h = hR := Subtype.ext hp_h
        rw [← this, hevG_apply]; exact hne0
      obtain ⟨x, hx⟩ := hopen evG hhR_ne0
      let g' : WithConv (A →ₐ[k] k) := WithConv.toConv (x.comp (IsScalarTower.toAlgHom k A Aloc_v))
      have hg'i0 : g'.ofConv (orbitCoord ρ v₀ i₀) ≠ 0 := fun h0 => by
        have h1 : x (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀) *
            IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)) = 1 := by
          rw [IsLocalization.Away.mul_invSelf, map_one]
        rw [map_mul] at h1
        have h2 : x (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀)) = 0 := h0
        rw [h2, zero_mul] at h1; exact zero_ne_one h1
      have hrat : ∀ j : Fin m, ρ.toAutHom g' v₀ j / ρ.toAutHom g' v₀ i₀ =
          ρ.toAutHom g w j / ρ.toAutHom g w i₀ := fun j => by
        have h1 := AlgHom.congr_fun hx (chart_v.rangeRestrict (MvPolynomial.X j))
        rw [hevG_apply] at h1
        have h1' : x (chart_v (MvPolynomial.X j)) = ρ.toAutHom g w j / ρ.toAutHom g w i₀ := by
          simpa [evG_poly] using h1
        have hL : x (chart_v (MvPolynomial.X j)) = ρ.toAutHom g' v₀ j / ρ.toAutHom g' v₀ i₀ := by
          rw [MvPolynomial.aeval_X, map_mul]
          have hinv : x (IsLocalization.Away.invSelf (orbitCoord ρ v₀ i₀)) =
              (x (algebraMap A Aloc_v (orbitCoord ρ v₀ i₀)))⁻¹ := by
            apply eq_inv_of_mul_eq_one_right
            rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
          rw [hinv, ← div_eq_mul_inv]
          have hev : ∀ l : Fin m, x (algebraMap A Aloc_v (orbitCoord ρ v₀ l)) = ρ.toAutHom g' v₀ l := fun l => by
            rw [← eval_orbitCoord]; rfl
          rw [hev j, hev i₀]
        exact hL.symm.trans h1'
      have hg'v0 : ρ.toAutHom g' v₀ i₀ ≠ 0 := by rwa [← eval_orbitCoord]
      let c : k := ρ.toAutHom g w i₀ / ρ.toAutHom g' v₀ i₀
      have hc : c ≠ 0 := div_ne_zero hgi0 hg'v0
      have hmemO : ρ.toAutHom g w ∈ O := ⟨c, g', hc, funext fun j => by
        rw [Pi.smul_apply, smul_eq_mul]
        have h1 := hrat j
        have h2 : ρ.toAutHom g w j = (ρ.toAutHom g' v₀ j / ρ.toAutHom g' v₀ i₀) * ρ.toAutHom g w i₀ :=
          ((div_eq_iff hgi0).mp h1.symm)
        rw [h2]; dsimp only [c]; ring⟩
      exact hw_orb_notO g hmemO
    let Aloc_w := Localization.Away (orbitCoord ρ w i₀)
    let chart_w : MvPolynomial (Fin m) k →ₐ[k] Aloc_w :=
      MvPolynomial.aeval fun j =>
        algebraMap A Aloc_w (orbitCoord ρ w j) * IsLocalization.Away.invSelf (orbitCoord ρ w i₀)
    let Rw := chart_w.range
    have _ : IsDomain Aloc_w :=
      IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hw_coord_ne))
    have _ : Algebra.FiniteType k Aloc_w :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := Aloc_w) inferInstance inferInstance
    have _ : IsDomain Rw := Subalgebra.isDomain Rw
    have _ : Algebra.FiniteType k Rw :=
      Algebra.FiniteType.of_surjective chart_w.rangeRestrict chart_w.rangeRestrict_surjective
    have hchart_w_eval : ∀ (φ : Aloc_w →ₐ[k] k) (p : MvPolynomial (Fin m) k),
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (IsScalarTower.toAlgHom k A Aloc_w))
        (ρ.toAutHom g w) i₀ ≠ 0 ∧
        φ (chart_w p) = MvPolynomial.eval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀) p := by
      intro φ p g
      have hgi0 : (ρ.toAutHom g w) i₀ ≠ 0 := by
        rw [← eval_orbitCoord]; intro h0
        have h1 : φ (algebraMap A Aloc_w (orbitCoord ρ w i₀) *
            IsLocalization.Away.invSelf (orbitCoord ρ w i₀)) = 1 := by
          rw [IsLocalization.Away.mul_invSelf, map_one]
        rw [map_mul] at h1
        have h2 : φ (algebraMap A Aloc_w (orbitCoord ρ w i₀)) = 0 := h0
        rw [h2, zero_mul] at h1; exact zero_ne_one h1
      refine ⟨hgi0, ?_⟩
      have hcomp : φ.comp chart_w = MvPolynomial.aeval (fun j => (ρ.toAutHom g w) j / (ρ.toAutHom g w) i₀) := by
        apply MvPolynomial.algHom_ext; intro j
        simp only [AlgHom.comp_apply, chart_w, MvPolynomial.aeval_X, map_mul]
        have hinv : φ (IsLocalization.Away.invSelf (orbitCoord ρ w i₀)) =
            (φ (algebraMap A Aloc_w (orbitCoord ρ w i₀)))⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        rw [hinv, ← div_eq_mul_inv]
        have hev : ∀ l : Fin m, φ (algebraMap A Aloc_w (orbitCoord ρ w l)) = ρ.toAutHom g w l := fun l => by
          rw [← eval_orbitCoord]; rfl
        rw [hev j, hev i₀]
      exact AlgHom.congr_fun hcomp p
    have hker_sub : ∀ p : MvPolynomial (Fin m) k, p ∈ RingHom.ker (chart_v.rangeRestrict : MvPolynomial (Fin m) k →+* chart_v.range) →
        chart_w.rangeRestrict p = 0 := by
      intro p hp
      apply Subtype.ext
      change chart_w p = 0
      have hnil : IsNilpotent (chart_w p) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        obtain ⟨hgi0, hev⟩ := hchart_w_eval φ p
        rw [hev]
        exact hker_vanish p (congrArg Subtype.val hp) _ (hw_orb_bar _) hgi0
      exact hnil.eq_zero
    have hph_ker_w : chart_w p_h = 0 := by
      have hnil : IsNilpotent (chart_w p_h) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        obtain ⟨hgi0, hev⟩ := hchart_w_eval φ p_h
        rw [hev]; exact hph_vanish _ hgi0
      exact hnil.eq_zero
    let eRv := Ideal.quotientKerAlgEquivOfSurjective (f := chart_v.rangeRestrict) chart_v.rangeRestrict_surjective
    let π : Rv →ₐ[k] Rw :=
      (Ideal.Quotient.liftₐ (RingHom.ker (chart_v.rangeRestrict : MvPolynomial (Fin m) k →+* chart_v.range)) chart_w.rangeRestrict
        hker_sub).comp eRv.symm.toAlgHom
    have hπ_apply : ∀ p : MvPolynomial (Fin m) k, π (chart_v.rangeRestrict p) = chart_w.rangeRestrict p := fun p => by
      have hsymm : eRv.symm (chart_v.rangeRestrict p) = Ideal.Quotient.mk _ p :=
        eRv.symm_apply_eq.mpr rfl
      change (Ideal.Quotient.liftₐ (RingHom.ker (chart_v.rangeRestrict : MvPolynomial (Fin m) k →+* chart_v.range)) chart_w.rangeRestrict hker_sub)
        (eRv.symm (chart_v.rangeRestrict p)) = _
      rw [hsymm]; rfl
    have hπ_surj : Function.Surjective π := by
      rintro ⟨_, p, rfl⟩
      exact ⟨chart_v.rangeRestrict p, hπ_apply p⟩
    have hker_ne_bot : RingHom.ker π.toRingHom ≠ ⊥ := by
      intro hbot
      have hmem : hR ∈ RingHom.ker π.toRingHom := by
        have h1 : chart_v.rangeRestrict p_h = hR := Subtype.ext hp_h
        change π hR = 0
        rw [← h1, hπ_apply]
        exact Subtype.ext hph_ker_w
      rw [hbot, Ideal.mem_bot] at hmem
      exact hhR_ne hmem
    have hker_ne_top : RingHom.ker π.toRingHom ≠ ⊤ := fun htop =>
      one_ne_zero (α := Rw) (by simpa using (htop ▸ Submodule.mem_top : (1 : Rv) ∈ RingHom.ker π.toRingHom))
    have hdim_lt : algDim Rw < algDim Rv := by
      let eQ := Ideal.quotientKerAlgEquivOfSurjective (f := π) hπ_surj
      have hdim_eq : algDim (Rv ⧸ RingHom.ker π.toRingHom) = algDim Rw :=
        algDim_eq_of_ringEquiv (A := Rv ⧸ RingHom.ker π.toRingHom) (B := Rw) eQ.toRingEquiv
      rw [← hdim_eq]
      exact algDim_quotient_lt_of_ne_bot (k := k) (I := RingHom.ker π.toRingHom) hker_ne_bot hker_ne_top
    have hdim_v : algDim Rv + algDim (A ⧸ stabLineHopfIdeal A ρ v₀) = algDim A :=
      algDim_orbitChart_add_stabLine ρ (hZ.ne_zero v₀ hv₀_Z) i₀ hv₀_coord_ne
    have hdim_w : algDim Rw + algDim (A ⧸ stabLineHopfIdeal A ρ w) = algDim A :=
      algDim_orbitChart_add_stabLine ρ hw0 i₀ hw_coord_ne
    have hmax := hv₀_max w hw_Z
    omega
  exact ⟨hO_closed, hO_sub, hO_inv⟩

/-- **Closed Orbit Lemma**: for any rational action `ρ : Comodule k A (Fin m → k)` of a connected
linear algebraic group `G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`) on a nonempty
`G(k)`-invariant projective Zariski-closed cone `Z ⊆ (Fin m → k)`, there exists `v₀ ∈ Z` whose
projective orbit cone `O = {c • ρ(g) v₀ | c ≠ 0, g ∈ G(k)}` is itself projective Zariski-closed
(`IsProjectiveClosed O`). -/
theorem exists_closed_orbit_of_isProjectiveClosed {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k))
    {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z) :
    ∃ v₀ ∈ Z,
      let O : Set (Fin m → k) :=
        { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g v₀ }
      IsProjectiveClosed O ∧ O ⊆ Z ∧
      (∀ (g : WithConv (A →ₐ[k] k)) (u : Fin m → k), u ∈ O → ρ.toAutHom g u ∈ O) := by
  classical
  have hleA : ∀ v ∈ Z, algDim (A ⧸ stabLineHopfIdeal A ρ v) ≤ algDim A := fun v _ => by
    have hne_top : stabLineHopfIdeal A ρ v ≠ ⊤ := fun htop => by
      have h1 : (1 : A) ∈ stabLineHopfIdeal A ρ v := htop ▸ Submodule.mem_top
      have h0 := h1 1 (stabLineSubgroup ρ v).one_mem
      rw [map_one] at h0; exact one_ne_zero h0
    exact algDim_quotient_le (k := k) (stabLineHopfIdeal A ρ v) hne_top
  have hex_codim : ∃ d : ℕ, ∃ v ∈ Z, algDim A - algDim (A ⧸ stabLineHopfIdeal A ρ v) = d := by
    obtain ⟨v, hv⟩ := hZ.nonempty
    exact ⟨_, v, hv, rfl⟩
  let dMin := Nat.find hex_codim
  obtain ⟨v₀, hv₀_Z, hv₀_codim⟩ := Nat.find_spec hex_codim
  have hv₀_max : ∀ w ∈ Z, algDim (A ⧸ stabLineHopfIdeal A ρ w) ≤
      algDim (A ⧸ stabLineHopfIdeal A ρ v₀) := fun w hw => by
    have hge : dMin ≤ algDim A - algDim (A ⧸ stabLineHopfIdeal A ρ w) :=
      Nat.find_min' hex_codim ⟨w, hw, rfl⟩
    have h1 := hleA v₀ hv₀_Z
    have h2 := hleA w hw
    omega
  exact ⟨v₀, hv₀_Z, orbit_isProjectiveClosed_of_max_stabLine ρ hZ hZ_inv hv₀_Z hv₀_max⟩

/-- On a reduced finite-type Hopf algebra `A` over `k = k̄`, `conjAlgEquiv (g₁ * g₂)` equals
`(conjAlgEquiv g₂) ∘ (conjAlgEquiv g₁)`. -/
lemma conjAlgEquiv_mul {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g₁ g₂ : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv (g₁ * g₂) a = conjAlgEquiv g₂ (conjAlgEquiv g₁ a) := by
  have hnil : IsNilpotent (conjAlgEquiv (g₁ * g₂) a - conjAlgEquiv g₂ (conjAlgEquiv g₁ a)) := by
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
    let h : WithConv (A →ₐ[k] k) := WithConv.toConv f
    have hL := AlgHom.congr_fun (comp_conjAlgEquiv h (g₁ * g₂)) a
    have hR1 := AlgHom.congr_fun (comp_conjAlgEquiv h g₂) (conjAlgEquiv g₁ a)
    have hR2 := AlgHom.congr_fun (comp_conjAlgEquiv (g₂ * h * g₂⁻¹) g₁) a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hL hR1 hR2
    have heq : (g₁ * g₂) * h * (g₁ * g₂)⁻¹ = g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹ := by group
    rw [map_sub]
    change h.ofConv (conjAlgEquiv (g₁ * g₂) a) - h.ofConv (conjAlgEquiv g₂ (conjAlgEquiv g₁ a)) = 0
    rw [hL, hR1, hR2, heq, sub_self]
  exact sub_eq_zero.mp hnil.eq_zero

/-- On a reduced finite-type Hopf algebra `A` over `k = k̄`, `(conjAlgEquiv g).symm = conjAlgEquiv g⁻¹`. -/
lemma conjAlgEquiv_symm_eq_inv {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (a : A) :
    (conjAlgEquiv g).symm a = conjAlgEquiv g⁻¹ a := by
  have hnil : IsNilpotent ((conjAlgEquiv g).symm a - conjAlgEquiv g⁻¹ a) := by
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
    let h : WithConv (A →ₐ[k] k) := WithConv.toConv f
    have hL := AlgHom.congr_fun (comp_conjAlgEquiv_symm h g) a
    have hR := AlgHom.congr_fun (comp_conjAlgEquiv h g⁻¹) a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hL hR
    rw [map_sub]
    change h.ofConv ((conjAlgEquiv g).symm a) - h.ofConv (conjAlgEquiv g⁻¹ a) = 0
    rw [hL, hR, inv_inv, sub_self]
  exact sub_eq_zero.mp hnil.eq_zero

lemma conjAlgEquiv_inv_apply {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv g⁻¹ (conjAlgEquiv g a) = a := by
  rw [← conjAlgEquiv_symm_eq_inv, AlgEquiv.symm_apply_apply]

lemma conjAlgEquiv_apply_inv {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv g (conjAlgEquiv g⁻¹ a) = a := by
  rw [← conjAlgEquiv_symm_eq_inv, AlgEquiv.apply_symm_apply]

/-- A Hopf ideal `I` of `A` defines a **Borel subgroup** of the connected linear algebraic group
`G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`) if `Spec (A ⧸ I)` is a maximal connected
solvable closed subgroup of `G` (equivalently, `I` is a minimal prime Hopf ideal with
`Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k))`). -/
def IsBorelIdeal (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] (I : Ideal A) : Prop :=
  ∃ (_ : I.IsHopfIdeal k), IsDomain (A ⧸ I) ∧ Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k)) ∧
  ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
    Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) → J ≤ I → J = I

/-- Helper: conjugating a prime Hopf ideal `I` by `g ∈ G(k)` preserves being a prime Hopf ideal,
`algDim`, solvability, and being a torus. -/
lemma conj_hopfIdeal_properties {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    let I' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I
    ∃ (_ : I'.IsHopfIdeal k), IsDomain (A ⧸ I') ∧ algDim (A ⧸ I') = algDim (A ⧸ I) ∧
    (∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I' x ↔ KillsIdeal k A I (g⁻¹ * x * g)) ∧
    (Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k)) → Group.IsSolvable (WithConv ((A ⧸ I') →ₐ[k] k))) ∧
    (IsTorus k (Spec[k] (A ⧸ I)) → IsTorus k (Spec[k] (A ⧸ I'))) := by
  intro I'
  let cB : A ≃ₐc[k] A := conjBialgEquiv g
  let φ : A →ₐc[k] (A ⧸ I) := (Bialgebra.Quotient.mkBialgHom I).comp cB.toBialgHom
  have hker : RingHom.ker φ.toAlgHom.toRingHom = I' := by
    ext a
    change Ideal.Quotient.mk I (conjAlgEquiv g a) = 0 ↔ conjAlgEquiv g a ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  have hhopf : I'.IsHopfIdeal k := hker ▸ isHopfIdeal_ker_bialgHom φ
  let eAlg : (A ⧸ I') ≃ₐ[k] (A ⧸ I) :=
    Ideal.quotientEquivAlgOfEq k hker.symm |>.trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φ.toAlgHom) (Ideal.Quotient.mk_surjective.comp cB.surjective))
  have hdom : IsDomain (A ⧸ I') := Function.Injective.isDomain eAlg.toRingHom eAlg.injective
  have hdim : algDim (A ⧸ I') = algDim (A ⧸ I) := algDim_eq_of_ringEquiv eAlg.toRingEquiv
  have hkills : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I' x ↔ KillsIdeal k A I (g⁻¹ * x * g) := by
    intro x
    have hcomp := comp_conjAlgEquiv_symm x g
    constructor
    · intro hx a ha
      have h1 := AlgHom.congr_fun hcomp a
      change x.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * x * g).ofConv a at h1
      rw [← h1]
      exact hx _ (by change conjAlgEquiv g ((conjAlgEquiv g).symm a) ∈ I; rwa [AlgEquiv.apply_symm_apply])
    · intro hx a ha
      have h1 := AlgHom.congr_fun hcomp (conjAlgEquiv g a)
      change x.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) = (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) at h1
      rw [AlgEquiv.symm_apply_apply] at h1
      rw [h1]; exact hx _ ha
  let eB : (A ⧸ I') ≃ₐc[k] (A ⧸ I) :=
    { __ := eAlg
      map_smul' := map_smul eAlg
      counit_comp := by
        apply LinearMap.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        have he : eAlg (Ideal.Quotient.mk I' a) = Ideal.Quotient.mk I (conjAlgEquiv g a) := rfl
        change Coalgebra.counit (R := k) (eAlg (Ideal.Quotient.mk I' a)) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I' a)
        rw [he, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        exact LinearMap.congr_fun cB.toBialgHom.counit_comp a
      map_comp_comul := by
        apply LinearMap.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        have he : eAlg (Ideal.Quotient.mk I' a) = Ideal.Quotient.mk I (conjAlgEquiv g a) := rfl
        change TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I' a)) =
          Coalgebra.comul (R := k) (eAlg (Ideal.Quotient.mk I' a))
        rw [he, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hcomp : TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I').toLinearMap (Ideal.Quotient.mkₐ k I').toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ
            TensorProduct.map cB.toBialgHom.toLinearMap cB.toBialgHom.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        have h1 := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
        have h2 := LinearMap.congr_fun cB.toBialgHom.map_comp_comul a
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2]; rfl }
  refine ⟨hhopf, hdom, hdim, hkills, fun hsolv => ?_, fun hT => ?_⟩
  · have hsurj : Function.Surjective (kPointsPullHom (k := k) eB.toBialgHom) := fun y =>
      ⟨kPointsPullHom (k := k) eB.symm.toBialgHom y, by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        change y.ofConv (eB.symm (eB z)) = y.ofConv z; rw [eB.symm_apply_apply]⟩
    exact Group.isSolvable_of_surjective hsurj
  · obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := A ⧸ I) hT
    exact (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr
      (isSplitTorus_of_bialgEquiv_diagM (eB.trans eD))

/-- **Existence of Borel Subgroups and Borel's Fixed-Point Conjugacy**:
every connected linear algebraic group `G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`)
possesses a Borel subgroup `I_B` (`IsBorelIdeal k A I_B`) such that every connected solvable closed
subgroup `Spec (A ⧸ J)` of `G` is `G(k)`-conjugate into `Spec (A ⧸ I_B)`. -/
theorem exists_borelIdeal_and_conjugate_le {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] :
    ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) →
        ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I_B ≤ J := by
  classical
  obtain ⟨n, ρ, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  by_cases hn : 2 ≤ n
  · -- Main case `n ≥ 2`: take a minimal-dimension closed `G`-orbit `O = G · [v₀]` in the flag variety.
    obtain ⟨hZ_cl, hZ_inv, hZ_solv⟩ := flagCone_properties (k := k) hn ρ hfaith
    let ρF := flagTensorComoduleFin ρ
    obtain ⟨v₀, hv₀_Z, hO_cl, _, hO_inv⟩ :=
      exists_closed_orbit_of_isProjectiveClosed ρF hZ_cl hZ_inv
    let O : Set (Fin (Fintype.card (FlagIdx n)) → k) :=
      { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ }
    let I_H : Ideal A := stabLineHopfIdeal A ρF v₀
    have _ : Algebra.FiniteType k (A ⧸ I_H) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
    obtain ⟨hIB_hopf, hIB_dom, hIH_le_IB, _, hIB_le_prime⟩ :=
      identityComponentPull_properties (k := k) I_H
    let I_B : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H) (identityComponentIdeal k (A ⧸ I_H))
    have hIB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k)) := by
      have _ : Group.IsSolvable (stabLineSubgroup ρF v₀) := hZ_solv v₀ hv₀_Z
      let emb : WithConv ((A ⧸ I_B) →ₐ[k] k) →* stabLineSubgroup ρF v₀ :=
        { toFun := fun x =>
            ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x,
              (killsIdeal_stabLineHopfIdeal_iff ρF (hZ_cl.ne_zero v₀ hv₀_Z) _).mp fun a ha => by
                change x.ofConv (Ideal.Quotient.mk I_B a) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIH_le_IB ha), map_zero]⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y => Subtype.ext (map_mul _ x y) }
      have hemb_inj : Function.Injective emb := fun x₁ x₂ h => by
        have h1 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x₁ =
            kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x₂ :=
          congrArg Subtype.val h
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
      let eRng : WithConv ((A ⧸ I_B) →ₐ[k] k) ≃* emb.range :=
        MulEquiv.ofBijective emb.rangeRestrict
          ⟨fun _ _ h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩
      exact Group.isSolvable_of_surjective (f := eRng.symm.toMonoidHom) eRng.symm.surjective
    have hconj_le : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) →
        ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I_B ≤ J := by
      intro J _ _ hJ_solv
      have _ : Algebra.FiniteType k (A ⧸ J) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
      let ρJ : Comodule k (A ⧸ J) (Fin (Fintype.card (FlagIdx n)) → k) :=
        comoduleMap ρF (Bialgebra.Quotient.mkBialgHom J)
      have hO_J_inv : ∀ (h : WithConv ((A ⧸ J) →ₐ[k] k)) u, u ∈ O → ρJ.toAutHom h u ∈ O := by
        intro h u hu
        rw [comoduleMap_toAutHom]
        exact hO_inv _ u hu
      obtain ⟨u, ⟨c₀, g, hc₀, rfl⟩, hfix⟩ := borel_fixed_point hJ_solv ρJ hO_cl hO_J_inv
      refine ⟨g, ?_⟩
      let J_back : Ideal A := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom J
      have hIH_le_Jback : I_H ≤ J_back := by
        intro a ha
        change conjAlgEquiv g⁻¹ a ∈ J
        have hnil : IsNilpotent (Ideal.Quotient.mk J (conjAlgEquiv g⁻¹ a)) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let hQ : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv f
          let h : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) hQ
          obtain ⟨c, hc, hch⟩ := hfix hQ
          rw [comoduleMap_toAutHom] at hch
          have hh_eq : WithConv.toConv (hQ.ofConv.comp (Bialgebra.Quotient.mkBialgHom J).toAlgHom) = h := rfl
          rw [hh_eq] at hch
          have hgh : g⁻¹ * h * g ∈ stabLineSubgroup ρF v₀ := by
            refine ⟨c, hc, ?_⟩
            have h1 : ρF.toAutHom h (ρF.toAutHom g v₀) = c • ρF.toAutHom g v₀ := by
              rw [map_smul, smul_comm] at hch
              have := congrArg (c₀⁻¹ • ·) hch
              simpa [hc₀] using this
            calc ρF.toAutHom (g⁻¹ * h * g) v₀
                = ρF.toAutHom g⁻¹ (ρF.toAutHom h (ρF.toAutHom g v₀)) := by rw [map_mul, map_mul]; rfl
              _ = ρF.toAutHom g⁻¹ (c • ρF.toAutHom g v₀) := by rw [h1]
              _ = c • ρF.toAutHom g⁻¹ (ρF.toAutHom g v₀) := map_smul _ _ _
              _ = c • v₀ := by
                  congr 1; change (ρF.toAutHom g⁻¹ * ρF.toAutHom g) v₀ = v₀
                  rw [← map_mul, inv_mul_cancel, map_one]; rfl
          have hkill := ha (g⁻¹ * h * g) hgh
          have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm h g) a
          change h.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * h * g).ofConv a at hcomp
          rw [conjAlgEquiv_symm_eq_inv] at hcomp
          exact hcomp.trans hkill
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      obtain ⟨_, hJb_dom, _, _, _, _⟩ := conj_hopfIdeal_properties g⁻¹ J
      have hJb_prime : J_back.IsPrime := (Ideal.Quotient.isDomain_iff_prime J_back).mp hJb_dom
      have hJb_counit : J_back ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
        intro a ha
        have h1 := Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha
        have h2 := LinearMap.congr_fun (conjBialgEquiv g⁻¹).toBialgHom.counit_comp a
        exact h2.symm.trans h1
      have hIB_le_Jb : I_B ≤ J_back := hIB_le_prime J_back hIH_le_Jback hJb_prime hJb_counit
      intro a ha
      have hmem := hIB_le_Jb (show conjAlgEquiv g a ∈ I_B from ha)
      change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ J at hmem
      rwa [conjAlgEquiv_inv_apply] at hmem
    refine ⟨I_B, ⟨hIB_hopf, hIB_dom, hIB_solv, ?_⟩, hconj_le⟩
    intro J _ _ hJ_solv hJ_le
    obtain ⟨g, hg⟩ := hconj_le J hJ_solv
    let I_B' := Ideal.comap (conjAlgEquiv g).toRingHom I_B
    obtain ⟨_, hIB'_dom, hIB'_dim, _, _, _⟩ := conj_hopfIdeal_properties g I_B
    have _ : Algebra.FiniteType k (A ⧸ I_B') :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B') Ideal.Quotient.mk_surjective
    have _ : Algebra.FiniteType k (A ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
    have _ : Algebra.FiniteType k (A ⧸ I_B) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
    let q₁ : (A ⧸ I_B') →ₐ[k] (A ⧸ J) := Ideal.Quotient.factorₐ k hg
    let q₂ : (A ⧸ J) →ₐ[k] (A ⧸ I_B) := Ideal.Quotient.factorₐ k hJ_le
    have hq₁_surj : Function.Surjective q₁ := Ideal.Quotient.factor_surjective hg
    have hq₂_surj : Function.Surjective q₂ := Ideal.Quotient.factor_surjective hJ_le
    have hle1 : algDim (A ⧸ J) ≤ algDim (A ⧸ I_B') := by
      let e₁0 := RingHom.quotientKerEquivOfSurjective (f := q₁.toRingHom) hq₁_surj
      let e₁ : ((A ⧸ I_B') ⧸ RingHom.ker q₁.toRingHom) ≃+* (A ⧸ J) :=
        { toEquiv := e₁0.toEquiv, map_mul' := e₁0.map_mul', map_add' := e₁0.map_add' }
      have hne : RingHom.ker q₁.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ J) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ I_B') ∈ RingHom.ker q₁.toRingHom))
      rw [← algDim_eq_of_ringEquiv e₁]
      exact algDim_quotient_le (k := k) _ hne
    have hle2 : algDim (A ⧸ I_B) ≤ algDim (A ⧸ J) := by
      let e₂0 := RingHom.quotientKerEquivOfSurjective (f := q₂.toRingHom) hq₂_surj
      let e₂ : ((A ⧸ J) ⧸ RingHom.ker q₂.toRingHom) ≃+* (A ⧸ I_B) :=
        { toEquiv := e₂0.toEquiv, map_mul' := e₂0.map_mul', map_add' := e₂0.map_add' }
      have hne : RingHom.ker q₂.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ I_B) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ J) ∈ RingHom.ker q₂.toRingHom))
      rw [← algDim_eq_of_ringEquiv e₂]
      exact algDim_quotient_le (k := k) _ hne
    have hIB'_dim' : algDim (A ⧸ I_B') = algDim (A ⧸ I_B) := hIB'_dim
    have hdim_eq : algDim (A ⧸ J) = algDim (A ⧸ I_B) := by omega
    let e₂0 := RingHom.quotientKerEquivOfSurjective (f := q₂.toRingHom) hq₂_surj
    let e₂ : ((A ⧸ J) ⧸ RingHom.ker q₂.toRingHom) ≃+* (A ⧸ I_B) :=
      { toEquiv := e₂0.toEquiv, map_mul' := e₂0.map_mul', map_add' := e₂0.map_add' }
    have hne2 : RingHom.ker q₂.toRingHom ≠ ⊤ := fun htop =>
      one_ne_zero (α := A ⧸ I_B) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ J) ∈ RingHom.ker q₂.toRingHom))
    have hker_bot : RingHom.ker q₂.toRingHom = ⊥ :=
      eq_bot_of_algDim_quotient_eq (k := k) (I := RingHom.ker q₂.toRingHom) hne2
        (by rw [algDim_eq_of_ringEquiv e₂, hdim_eq])
    apply le_antisymm hJ_le
    intro a ha
    have hmem : Ideal.Quotient.mk J a ∈ RingHom.ker q₂.toRingHom := by
      change Ideal.Quotient.mk I_B a = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [hker_bot, Ideal.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  · have hG_comm : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ => by
      apply hfaith; apply LinearEquiv.ext; intro v; ext i
      have hi : i.1 < n := i.2
      have hne : n = 1 := by omega
      have h0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [h0]
      have hsc : ∀ (g : WithConv (A →ₐ[k] k)) (w : Fin n → k),
          ρ.toAutHom g w ⟨0, by omega⟩ =
            ρ.toAutHom g (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ * w ⟨0, by omega⟩ := fun g w => by
        have hw : w = w ⟨0, by omega⟩ • (Pi.single ⟨0, by omega⟩ (1 : k) : Fin n → k) := by
          ext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj]; simp
        conv_lhs => rw [hw, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have h12 : ρ.toAutHom (g₁ * g₂) v ⟨0, by omega⟩ =
          ρ.toAutHom g₁ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ *
          (ρ.toAutHom g₂ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ * v ⟨0, by omega⟩) := by
        rw [map_mul]; change ρ.toAutHom g₁ (ρ.toAutHom g₂ v) ⟨0, by omega⟩ = _
        rw [hsc g₁, hsc g₂]
      have h21 : ρ.toAutHom (g₂ * g₁) v ⟨0, by omega⟩ =
          ρ.toAutHom g₂ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ *
          (ρ.toAutHom g₁ (Pi.single ⟨0, by omega⟩ (1 : k)) ⟨0, by omega⟩ * v ⟨0, by omega⟩) := by
        rw [map_mul]; change ρ.toAutHom g₂ (ρ.toAutHom g₁ v) ⟨0, by omega⟩ = _
        rw [hsc g₂, hsc g₁]
      rw [h12, h21]; ring
    have hbot_hopf : (⊥ : Ideal A).IsHopfIdeal k := by
      convert isHopfIdeal_ker_bialgHom (BialgHom.id k A); ext x; simp
    let eBot : (A ⧸ (⊥ : Ideal A)) ≃ₐ[k] A :=
      AlgEquiv.ofCommutes (RingEquiv.quotientBot A) (fun _ => rfl)
    have hbot_dom : IsDomain (A ⧸ (⊥ : Ideal A)) := Function.Injective.isDomain eBot.toRingHom eBot.injective
    have hbot_solv : Group.IsSolvable (WithConv ((A ⧸ (⊥ : Ideal A)) →ₐ[k] k)) := by
      refine Group.isSolvable_of_comm fun x₁ x₂ => ?_
      have h1 := hG_comm (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (⊥ : Ideal A)) x₁)
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (⊥ : Ideal A)) x₂)
      rw [← map_mul, ← map_mul] at h1
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
    refine ⟨⊥, ⟨hbot_hopf, hbot_dom, hbot_solv, fun J _ _ _ hle => le_antisymm hle bot_le⟩,
      fun J _ _ _ => ⟨1, fun a ha => by
        change conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) a ∈ (⊥ : Ideal A) at ha
        rw [Ideal.mem_bot] at ha
        have h0 : a = 0 := (conjAlgEquiv (1 : WithConv (A →ₐ[k] k))).injective (ha.trans (map_zero _).symm)
        rw [h0]; exact J.zero_mem⟩⟩

/-- **Conjugacy of Borel Subgroups**: any two Borel subgroups of a connected linear algebraic group
`G = Spec A` over `k = k̄` are `G(k)`-conjugate. -/
theorem borelIdeals_conjugate {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {I₁ I₂ : Ideal A}
    (hB₁ : IsBorelIdeal k A I₁) (hB₂ : IsBorelIdeal k A I₂) :
    ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I₁ = I₂ := by
  obtain ⟨I₀, hB₀, hconj⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨h1_h, h1_d, h1_s, h1_min⟩ := hB₁
  obtain ⟨h2_h, h2_d, h2_s, h2_min⟩ := hB₂
  obtain ⟨h0_h, h0_d, h0_s, _⟩ := hB₀
  obtain ⟨g₁, hg₁⟩ := hconj I₁ h1_s
  obtain ⟨g₂, hg₂⟩ := hconj I₂ h2_s
  obtain ⟨hc1_h, hc1_d, _, _, hc1_s, _⟩ := conj_hopfIdeal_properties g₁ I₀
  obtain ⟨hc2_h, hc2_d, _, _, hc2_s, _⟩ := conj_hopfIdeal_properties g₂ I₀
  have heq₁ : Ideal.comap (conjAlgEquiv g₁).toRingHom I₀ = I₁ :=
    h1_min _ (hc1_s h0_s) hg₁
  have heq₂ : Ideal.comap (conjAlgEquiv g₂).toRingHom I₀ = I₂ :=
    h2_min _ (hc2_s h0_s) hg₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [← heq₂, ← heq₁]
  ext a
  change conjAlgEquiv g₁ (conjAlgEquiv (g₂ * g₁⁻¹) a) ∈ I₀ ↔ conjAlgEquiv g₂ a ∈ I₀
  rw [← conjAlgEquiv_mul (g₂ * g₁⁻¹) g₁ a, inv_mul_cancel_right]

/-- Every connected solvable closed subgroup of `G = Spec A` is contained in some Borel subgroup. -/
theorem exists_borelIdeal_le_of_solvable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hsolv : Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k))) :
    ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧ I_B ≤ J := by
  obtain ⟨I₀, hB₀, hconj⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨g, hg⟩ := hconj J hsolv
  obtain ⟨h0_h, h0_d, h0_s, h0_min⟩ := hB₀
  obtain ⟨h_hopf, h_dom, _, _, h_solv, _⟩ := conj_hopfIdeal_properties g I₀
  let I_B := Ideal.comap (conjAlgEquiv g).toRingHom I₀
  refine ⟨I_B, ⟨h_hopf, h_dom, h_solv h0_s, ?_⟩, hg⟩
  intro K _ _ hK_solv hK_le
  obtain ⟨hK'_hopf, hK'_dom, _, _, hK'_solv, _⟩ := conj_hopfIdeal_properties g⁻¹ K
  let K' := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom K
  have hK'_le : K' ≤ I₀ := fun a ha => by
    have hmem : conjAlgEquiv g⁻¹ a ∈ I_B := hK_le ha
    change conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ I₀ at hmem
    rwa [conjAlgEquiv_apply_inv] at hmem
  have hK'_eq : K' = I₀ := h0_min K' (hK'_solv hK_solv) hK'_le
  ext a
  constructor
  · intro ha
    have : conjAlgEquiv g a ∈ K' := by
      change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ K
      rwa [conjAlgEquiv_inv_apply]
    rwa [hK'_eq] at this
  · intro ha
    have : conjAlgEquiv g a ∈ K' := hK'_eq.symm ▸ ha
    change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ K at this
    rwa [conjAlgEquiv_inv_apply] at this

/-- The group of `k`-points of a torus is solvable (it is commutative). -/
lemma torus_solvable {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k)) := by
  obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := A ⧸ I) hT
  refine Group.isSolvable_of_comm fun x₁ x₂ => ?_
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
  rw [← eD.symm_apply_apply y]; generalize eD y = f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
  | single v c =>
    have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v c) =
        c • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
      have hsr : AddMonoidAlgebra.single v c = c • AddMonoidAlgebra.single v (1 : k) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
    have hcom : Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c)) =
        c • (eD.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
          eD.symm (AddMonoidAlgebra.single v (1 : k))) := by
      have h1 := LinearMap.congr_fun eD.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v c)
      simp only [LinearMap.comp_apply] at h1
      change TensorProduct.map eD.symm.toBialgHom.toLinearMap eD.symm.toBialgHom.toLinearMap
        (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v c)) =
        Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c)) at h1
      rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
      (Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c)))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
      (Coalgebra.comul (R := k) (eD.symm (AddMonoidAlgebra.single v c))))
    rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]

/-- **Theorem (1) — Conjugacy of Maximal Tori (Hopf-Ideal Form)**:
in any connected linear algebraic group `G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`)
over an algebraically closed field `k = k̄`, any two maximal tori `Spec (A ⧸ I₁)` and
`Spec (A ⧸ I₂)` are `G(k)`-conjugate. -/
theorem maximalTori_conjugate {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsMaxTorusIdeal k A I₁)
    (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)]
    (hT₂ : IsMaxTorusIdeal k A I₂) :
    ∃ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I₂ = I₁ := by
  classical
  obtain ⟨I_B, hB, hIB_le_1⟩ := exists_borelIdeal_le_of_solvable I₁ (torus_solvable I₁ hT₁.isTorus)
  obtain ⟨hB_h, hB_d, hB_s, hB_min⟩ := hB
  obtain ⟨I_B₂, hB₂, hIB2_le_2⟩ := exists_borelIdeal_le_of_solvable I₂ (torus_solvable I₂ hT₂.isTorus)
  obtain ⟨g₀, hg₀⟩ := borelIdeals_conjugate hB₂ ⟨hB_h, hB_d, hB_s, hB_min⟩
  let I₂' : Ideal A := Ideal.comap (conjAlgEquiv g₀).toRingHom I₂
  obtain ⟨hI2'_hopf, hI2'_dom, _, _, _, hI2'_tor⟩ := conj_hopfIdeal_properties g₀ I₂
  have hIB_le_2' : I_B ≤ I₂' := fun a ha => by
    rw [← hg₀] at ha
    exact hIB2_le_2 ha
  let B := A ⧸ I_B
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  let J₁ : Ideal B := I₁.map (Ideal.Quotient.mk I_B)
  let J₂ : Ideal B := I₂'.map (Ideal.Quotient.mk I_B)
  have hpush : ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)],
      I_B ≤ I → IsTorus k (Spec[k] (A ⧸ I)) →
      (∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)],
        IsTorus k (Spec[k] (A ⧸ K)) → K ≤ I → K = I) →
      let J := I.map (Ideal.Quotient.mk I_B)
      ∃ (_ : J.IsHopfIdeal k), IsDomain (B ⧸ J) ∧
      IsTorus k (Spec[k] (B ⧸ J)) ∧
      (∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k (Spec[k] (B ⧸ K)) → K ≤ J → K = J) := by
    intro I _ _ hle hTI hmaxI J
    let πI : B →ₐc[k] (A ⧸ I) :=
      { __ := Ideal.Quotient.factorₐ k hle
        map_smul' := map_smul (Ideal.Quotient.factorₐ k hle)
        counit_comp := by
          apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_B a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map (Ideal.Quotient.factorₐ k hle).toLinearMap
              (Ideal.Quotient.factorₐ k hle).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_B a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map (Ideal.Quotient.factorₐ k hle).toLinearMap
              (Ideal.Quotient.factorₐ k hle).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_B).toLinearMap (Ideal.Quotient.mkₐ k I_B).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    have hkerJ : RingHom.ker πI.toAlgHom.toRingHom = J := by
      ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      constructor
      · intro hx
        have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
        exact Ideal.mem_map_of_mem _ ha
      · intro hx
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
        obtain ⟨a', ha', heq⟩ := hx
        have hdiff : a' - a ∈ I_B := Ideal.Quotient.eq.mp heq
        have ha : a ∈ I := by
          have : a = a' - (a' - a) := by ring
          rw [this]; exact I.sub_mem ha' (hle hdiff)
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hJ_hopf : J.IsHopfIdeal k := hkerJ ▸ isHopfIdeal_ker_bialgHom πI
    let eAlg : (B ⧸ J) ≃ₐ[k] (A ⧸ I) :=
      Ideal.quotientEquivAlgOfEq k hkerJ.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := πI.toAlgHom) (Ideal.Quotient.factor_surjective hle))
    have hJ_dom : IsDomain (B ⧸ J) := Function.Injective.isDomain eAlg.toRingHom eAlg.injective
    let eB : (B ⧸ J) ≃ₐc[k] (A ⧸ I) :=
      { __ := eAlg
        map_smul' := map_smul eAlg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_B a))
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_B a))) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_B).toLinearMap (Ideal.Quotient.mkₐ k I_B).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := A ⧸ I) hTI
    have hJ_tor : IsTorus k (Spec[k] (B ⧸ J)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eB.trans eD))
    refine ⟨hJ_hopf, hJ_dom, hJ_tor, fun K _ _ hKT hK_le => ?_⟩
    let K_A : Ideal A := Ideal.comap (Ideal.Quotient.mk I_B) K
    let φK : A →ₐc[k] (B ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_B)
    have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = K_A := by
      ext a; exact Ideal.Quotient.eq_zero_iff_mem
    have hKA_hopf : K_A.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
    let eKA_alg : (A ⧸ K_A) ≃ₐ[k] (B ⧸ K) :=
      Ideal.quotientEquivAlgOfEq k hkerKA.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
    have hKA_dom : IsDomain (A ⧸ K_A) := Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
    let eKA : (A ⧸ K_A) ≃ₐc[k] (B ⧸ K) :=
      { __ := eKA_alg
        map_smul' := map_smul eKA_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk K (Ideal.Quotient.mk I_B a)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk K_A a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk K_A a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk K (Ideal.Quotient.mk I_B a))
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k K).toLinearMap (Ideal.Quotient.mkₐ k K).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_B).toLinearMap (Ideal.Quotient.mkₐ k I_B).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := B ⧸ K) hKT
    have hKA_tor : IsTorus k (Spec[k] (A ⧸ K_A)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
    have hKA_le : K_A ≤ I := fun a ha => by
      have h1 : Ideal.Quotient.mk I_B a ∈ J := hK_le ha
      rw [← hkerJ] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hKA_eq : K_A = I := hmaxI K_A hKA_tor hKA_le
    apply le_antisymm hK_le
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hkerJ] at hx
    have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [← hKA_eq] at ha; exact ha
  have hmax2' : ∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)],
      IsTorus k (Spec[k] (A ⧸ K)) → K ≤ I₂' → K = I₂' := by
    intro K _ _ hKT hKle
    obtain ⟨hK'_hopf, hK'_dom, _, _, _, hK'_tor⟩ := conj_hopfIdeal_properties g₀⁻¹ K
    let K' := Ideal.comap (conjAlgEquiv g₀⁻¹).toRingHom K
    have hK'_le : K' ≤ I₂ := fun a ha => by
      have hmem : conjAlgEquiv g₀⁻¹ a ∈ I₂' := hKle ha
      change conjAlgEquiv g₀ (conjAlgEquiv g₀⁻¹ a) ∈ I₂ at hmem
      rwa [conjAlgEquiv_apply_inv] at hmem
    have hK'_eq : K' = I₂ := hT₂.forall_eq K' (hK'_tor hKT) hK'_le
    ext a
    constructor
    · intro ha
      have : conjAlgEquiv g₀ a ∈ K' := by
        change conjAlgEquiv g₀⁻¹ (conjAlgEquiv g₀ a) ∈ K
        rwa [conjAlgEquiv_inv_apply]
      rwa [hK'_eq] at this
    · intro ha
      have : conjAlgEquiv g₀ a ∈ K' := hK'_eq.symm ▸ ha
      change conjAlgEquiv g₀⁻¹ (conjAlgEquiv g₀ a) ∈ K at this
      rwa [conjAlgEquiv_inv_apply] at this
  obtain ⟨hJ1_hopf, hJ1_dom, hJ1_tor, hJ1_max⟩ := hpush I₁ hIB_le_1 hT₁.isTorus hT₁.forall_eq
  obtain ⟨hJ2_hopf, hJ2_dom, hJ2_tor, hJ2_max⟩ := hpush I₂' hIB_le_2' (hI2'_tor hT₂.isTorus) hmax2'
  obtain ⟨uB, _, huB⟩ :=
    maximalTori_conjugate_in_solvable_of_maximal hB_s J₁ ((isMaxTorusIdeal_iff _).2 ⟨hJ1_tor, hJ1_max⟩) J₂ ((isMaxTorusIdeal_iff _).2 ⟨hJ2_tor, hJ2_max⟩)
  let u : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) uB
  refine ⟨u * g₀, ?_⟩
  have hmk_conj : ∀ a : A, Ideal.Quotient.mk I_B (conjAlgEquiv u a) =
      conjAlgEquiv uB (Ideal.Quotient.mk I_B a) := fun a => by
    have hnil : IsNilpotent (Ideal.Quotient.mk I_B (conjAlgEquiv u a) - conjAlgEquiv uB (Ideal.Quotient.mk I_B a)) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
      let yB : WithConv (B →ₐ[k] k) := WithConv.toConv f
      let y : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) yB
      have hL : f (Ideal.Quotient.mk I_B (conjAlgEquiv u a)) = (u * y * u⁻¹).ofConv a :=
        AlgHom.congr_fun (comp_conjAlgEquiv y u) a
      have hR : f (conjAlgEquiv uB (Ideal.Quotient.mk I_B a)) = (uB * yB * uB⁻¹).ofConv (Ideal.Quotient.mk I_B a) :=
        AlgHom.congr_fun (comp_conjAlgEquiv yB uB) (Ideal.Quotient.mk I_B a)
      have hmul : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) (uB * yB * uB⁻¹) = u * y * u⁻¹ := by
        rw [map_mul, map_mul, map_inv]
      rw [map_sub, hL, hR, ← hmul]; exact sub_self _
    exact sub_eq_zero.mp hnil.eq_zero
  ext a
  change conjAlgEquiv (u * g₀) a ∈ I₂ ↔ a ∈ I₁
  rw [conjAlgEquiv_mul u g₀ a]
  have hmem2' : conjAlgEquiv g₀ (conjAlgEquiv u a) ∈ I₂ ↔ conjAlgEquiv u a ∈ I₂' := Iff.rfl
  rw [hmem2']
  have hI2'_iff : ∀ x : A, x ∈ I₂' ↔ Ideal.Quotient.mk I_B x ∈ J₂ := fun x => by
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨y, hy, heq⟩ := hx
      have hdiff : y - x ∈ I_B := Ideal.Quotient.eq.mp heq
      have : x = y - (y - x) := by ring
      rw [this]; exact I₂'.sub_mem hy (hIB_le_2' hdiff)
  have hI1_iff : ∀ x : A, x ∈ I₁ ↔ Ideal.Quotient.mk I_B x ∈ J₁ := fun x => by
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨y, hy, heq⟩ := hx
      have hdiff : y - x ∈ I_B := Ideal.Quotient.eq.mp heq
      have : x = y - (y - x) := by ring
      rw [this]; exact I₁.sub_mem hy (hIB_le_1 hdiff)
  rw [hI2'_iff, hI1_iff, hmk_conj, ← huB]
  rfl

omit [IsAlgClosed k] in
/-- **Existence of Maximal Tori**: every connected linear algebraic group `G = Spec A` over
`k = k̄` possesses a maximal torus `I_T` (in fact, every torus of `G` is contained in a maximal
torus of `G`). -/
theorem exists_maximalTorus_le {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k (Spec[k] (A ⧸ I_S))) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsTorus k (Spec[k] (A ⧸ I_T)) ∧ I_T ≤ I_S ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I_T → J = I_T := by
  classical
  have hex : ∃ d : ℕ, ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
      IsTorus k (Spec[k] (A ⧸ J)) ∧ J ≤ I_S ∧
      algDim A - algDim (A ⧸ J) = d :=
    ⟨algDim A - algDim (A ⧸ I_S), I_S, inferInstance, inferInstance, hS, le_rfl, rfl⟩
  let dMin := Nat.find hex
  obtain ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_le, hT_codim⟩ := Nat.find_spec hex
  refine ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_le, ?_⟩
  intro J _ _ hJ_tor hJ_le
  have hle_A : algDim (A ⧸ J) ≤ algDim A :=
    algDim_quotient_le (k := k) J ((Ideal.Quotient.isDomain_iff_prime J).mp inferInstance).ne_top
  have hle_T : algDim (A ⧸ I_T) ≤ algDim A :=
    algDim_quotient_le (k := k) I_T ((Ideal.Quotient.isDomain_iff_prime I_T).mp inferInstance).ne_top
  have hge_d : dMin ≤ algDim A - algDim (A ⧸ J) :=
    Nat.find_min' hex ⟨J, inferInstance, inferInstance, hJ_tor, hJ_le.trans hT_le, rfl⟩
  let q : (A ⧸ J) →ₐ[k] (A ⧸ I_T) := Ideal.Quotient.factorₐ k hJ_le
  have hq_surj : Function.Surjective q := Ideal.Quotient.factor_surjective hJ_le
  let eQ0 := RingHom.quotientKerEquivOfSurjective (f := q.toRingHom) hq_surj
  let eQ : ((A ⧸ J) ⧸ RingHom.ker q.toRingHom) ≃+* (A ⧸ I_T) :=
    { toEquiv := eQ0.toEquiv, map_mul' := eQ0.map_mul', map_add' := eQ0.map_add' }
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_T) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_T) Ideal.Quotient.mk_surjective
  have hker_ne : RingHom.ker q.toRingHom ≠ ⊤ := fun htop =>
    one_ne_zero (α := A ⧸ I_T) (by simpa using (htop ▸ Submodule.mem_top : (1 : A ⧸ J) ∈ RingHom.ker q.toRingHom))
  have hle_TJ : algDim (A ⧸ I_T) ≤ algDim (A ⧸ J) := by
    rw [← algDim_eq_of_ringEquiv eQ]; exact algDim_quotient_le (k := k) _ hker_ne
  have hdim_eq : algDim (A ⧸ J) = algDim (A ⧸ I_T) := by omega
  have hker_bot : RingHom.ker q.toRingHom = ⊥ :=
    eq_bot_of_algDim_quotient_eq (k := k) (I := RingHom.ker q.toRingHom) hker_ne
      (by rw [algDim_eq_of_ringEquiv eQ, hdim_eq])
  apply le_antisymm hJ_le
  intro a ha
  have hmem : Ideal.Quotient.mk J a ∈ RingHom.ker q.toRingHom :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rw [hker_bot, Ideal.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

end ClosedOrbits

end GroupScheme

end AlgebraicGeometry

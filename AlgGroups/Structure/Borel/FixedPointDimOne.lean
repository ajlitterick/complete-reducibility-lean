/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.ValuationsAtInfinity

/-!
# The Borel fixed point theorem in dimension one

`borel_fixed_point_dim_one`: a connected one-dimensional group acting on a nonempty projective closed set has a fixed point.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section OneDimBorel

variable {k A : Type u} [Field k] [IsAlgClosed k]
variable [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **1-dimensional Borel Fixed Point Theorem**: Let `G = Spec A` be a connected 1-dimensional
linear algebraic group over `k = k̄` (`[IsDomain A]`, `algDim A = 1`), acting via a comodule
`ρ : Comodule k A (Fin m → k)` on a nonempty Zariski-closed projective subset `Z ⊆ ℙ(k^m)`.
Then `G(k)` fixes a point of `Z`, i.e., there exists `v_* ∈ Z` whose line `k · v_*` is invariant
under every `g ∈ G(k)`. -/
theorem borel_fixed_point_dim_one
    (hdim : algDim A = 1) {m : ℕ}
    (ρ : Comodule k A (Fin m → k))
    {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z) :
    ∃ v : Fin m → k, v ∈ Z ∧
      ∀ g : WithConv (A →ₐ[k] k), ∃ c : k, c ≠ 0 ∧ ρ.toAutHom g v = c • v := by
  classical
  let K := FractionRing A
  obtain ⟨hne_V, hfin_V, hres_V⟩ := valuationsAtInfinity_properties (k := k) (A := A) hdim
  obtain ⟨v₀, hv₀⟩ := hZ.nonempty
  have hv₀_ne : v₀ ≠ 0 := hZ.ne_zero v₀ hv₀
  obtain ⟨F, hF⟩ := hZ.exists_polys
  let b : Module.Basis (Fin m) k (Fin m → k) := Pi.basisFun k (Fin m)
  let w : Fin m → A := fun i => ∑ j : Fin m, ρ.matrixCoeff b i j * algebraMap k A (v₀ j)
  have hw_eval : ∀ (g : WithConv (A →ₐ[k] k)) (i : Fin m),
      g.ofConv (w i) = ρ.toAutHom g v₀ i := by
    intro g i
    dsimp only [w]
    rw [map_sum]
    have hv₀_sum : v₀ = ∑ j : Fin m, v₀ j • b j := by
      ext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp [b]
      · intro j _ hjl; simp [b, hjl.symm]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    conv_rhs => rw [hv₀_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AlgHom.commutes, map_smul, Pi.smul_apply, smul_eq_mul]
    have hcoeff : ρ.toAutHom g (b j) i = g.ofConv (ρ.matrixCoeff b i j) := by
      change (TensorProduct.rid k (Fin m → k))
        (g.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (b j))) i = _
      rw [ρ.coact_basis b j, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [b, TensorProduct.rid_tmul]
      · intro l _ hli; simp [b, TensorProduct.rid_tmul, hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hcoeff, mul_comm]; rfl
  have hw_ne_zero : ∃ i : Fin m, w i ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin m, v₀ i ≠ 0 := Function.ne_iff.mp hv₀_ne
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 := hw_eval 1 i
    rw [h0, map_zero, map_one] at h1
    exact h1.symm
  have _ : Nonempty (Fin m) := let ⟨i, _⟩ := hw_ne_zero; ⟨i⟩
  have hleft_w : ∀ (g : WithConv (A →ₐ[k] k)) (i : Fin m),
      leftTransAlgHom g (w i) =
        ∑ l : Fin m, algebraMap k A (g.ofConv (ρ.matrixCoeff b i l)) * w l := by
    intro g i
    dsimp only [w]
    rw [map_sum]
    simp_rw [map_mul, AlgHom.commutes, Finset.mul_sum]
    have hleft_coeff : ∀ j : Fin m,
        leftTransAlgHom g (ρ.matrixCoeff b i j) =
          ∑ l : Fin m, algebraMap k A (g.ofConv (ρ.matrixCoeff b i l)) * ρ.matrixCoeff b l j := by
      intro j
      change (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g.ofConv) (AlgHom.id k A)
        (fun _ _ => Commute.all _ _)) (Coalgebra.comul (R := k) (ρ.matrixCoeff b i j)) = _
      rw [ρ.comul_matrixCoeff b i j, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Algebra.TensorProduct.lift_tmul]
    simp_rw [hleft_coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hleft_eval : ∀ (g h : WithConv (A →ₐ[k] k)) (a : A),
      h.ofConv (leftTransAlgHom g a) = (g * h).ofConv a := by
    intro g h a
    change h.ofConv ((Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g.ofConv) (AlgHom.id k A)
      (fun _ _ => Commute.all _ _)) (Coalgebra.comul (R := k) a)) = _
    rw [AlgHom.convMul_def]
    have hcomp : h.ofConv.comp (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g.ofConv)
        (AlgHom.id k A) (fun _ _ => Commute.all _ _)) =
      (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map g.ofConv h.ofConv) := by
      apply Algebra.TensorProduct.ext'
      intro a₁ a₂
      simp [Algebra.TensorProduct.lift_tmul, AlgHom.commutes]
    exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
  have hleft_comp : ∀ (g₁ g₂ : WithConv (A →ₐ[k] k)),
      (leftTransAlgHom g₂).comp (leftTransAlgHom g₁) = leftTransAlgHom (g₁ * g₂) := by
    intro g₁ g₂
    apply AlgHom.ext; intro a
    apply eq_of_sub_eq_zero
    have hnil := isNilpotent_of_forall_algHom_eq_zero (k := k)
      (a := leftTransAlgHom g₂ (leftTransAlgHom g₁ a) - leftTransAlgHom (g₁ * g₂) a) fun h => by
      rw [map_sub]
      change (WithConv.toConv h).ofConv (leftTransAlgHom g₂ (leftTransAlgHom g₁ a)) -
        (WithConv.toConv h).ofConv (leftTransAlgHom (g₁ * g₂) a) = 0
      rw [hleft_eval, hleft_eval, hleft_eval, mul_assoc, sub_self]
    exact hnil.eq_zero
  have hleft_one : leftTransAlgHom (1 : WithConv (A →ₐ[k] k)) = AlgHom.id k A := by
    apply AlgHom.ext; intro a
    apply eq_of_sub_eq_zero
    have hnil := isNilpotent_of_forall_algHom_eq_zero (k := k)
      (a := leftTransAlgHom (1 : WithConv (A →ₐ[k] k)) a - a) fun h => by
      rw [map_sub]
      change (WithConv.toConv h).ofConv (leftTransAlgHom 1 a) - (WithConv.toConv h).ofConv a = 0
      rw [hleft_eval, one_mul, sub_self]
    exact hnil.eq_zero
  let leftEquiv (g : WithConv (A →ₐ[k] k)) : A ≃ₐ[k] A :=
    { __ := leftTransAlgHom g
      invFun := leftTransAlgHom g⁻¹
      left_inv := fun a => by
        have := AlgHom.congr_fun (hleft_comp g g⁻¹) a
        rw [mul_inv_cancel, hleft_one] at this; exact this
      right_inv := fun a => by
        have := AlgHom.congr_fun (hleft_comp g⁻¹ g) a
        rw [inv_mul_cancel, hleft_one] at this; exact this }
  let leftFieldEquiv (g : WithConv (A →ₐ[k] k)) : K ≃+* K :=
    IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors A) (T := nonZeroDivisors A)
      K K (leftEquiv g).toRingEquiv (by
      ext x; simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact fun h => ha ((leftEquiv g).injective (h.trans (map_zero _).symm))
      · intro hx
        refine ⟨(leftEquiv g).symm x, ?_, (leftEquiv g).apply_symm_apply x⟩
        exact fun h => hx (by rw [← (leftEquiv g).apply_symm_apply x, h, map_zero]))
  have hleftField_alg : ∀ (g : WithConv (A →ₐ[k] k)) (a : A),
      leftFieldEquiv g (algebraMap A K a) = algebraMap A K (leftTransAlgHom g a) :=
    fun g a => IsLocalization.ringEquivOfRingEquiv_eq _ a
  have hleftField_k : ∀ (g : WithConv (A →ₐ[k] k)) (r : k),
      leftFieldEquiv g (algebraMap k K r) = algebraMap k K r := by
    intro g r
    rw [IsScalarTower.algebraMap_apply k A K, hleftField_alg, AlgHom.commutes]
  have hcomap_mem : ∀ (g : WithConv (A →ₐ[k] k)) (V : ValuationSubring K),
      V ∈ valuationsAtInfinity k A → comapVal (leftFieldEquiv g) V ∈ valuationsAtInfinity k A := by
    intro g V ⟨hkV, hnotA⟩
    refine ⟨fun r => ?_, fun hall => hnotA fun a => ?_⟩
    · rw [mem_comapVal, hleftField_k]; exact hkV r
    · have h1 := hall (leftTransAlgHom g⁻¹ a)
      rw [mem_comapVal, hleftField_alg] at h1
      have h2 : leftTransAlgHom g (leftTransAlgHom g⁻¹ a) = a := (leftEquiv g).apply_symm_apply a
      rwa [h2] at h1
  let V_inf := valuationsAtInfinity k A
  have hex_max : ∀ V : V_inf, ∃ i₀ : Fin m,
      w i₀ ≠ 0 ∧ ∀ j : Fin m, algebraMap A K (w j) / algebraMap A K (w i₀) ∈ V.1 := by
    intro V
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin m => V.1.valuation (algebraMap A K (w i))) Finset.univ_nonempty
    have hi₀0 : w i₀ ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ := hw_ne_zero
      have hle := hmax j (Finset.mem_univ j)
      rw [h0, map_zero, map_zero] at hle
      have hzero : V.1.valuation (algebraMap A K (w j)) = 0 := le_antisymm hle zero_le
      have hwj0 : algebraMap A K (w j) = 0 := (Valuation.zero_iff _).mp hzero
      exact hj (IsFractionRing.injective A K (by simpa using hwj0))
    refine ⟨i₀, hi₀0, fun j => ?_⟩
    rw [← V.1.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hmax j (Finset.mem_univ j)) zero_le
  choose res hres_k hres_ker using fun V : V_inf => hres_V V.1 V.2
  choose idx hidx_ne hidx_mem using hex_max
  let pt (V : V_inf) : Fin m → k := fun j =>
    res V ⟨algebraMap A K (w j) / algebraMap A K (w (idx V)), hidx_mem V j⟩
  -- Step A: For every `V : V_inf`, `pt V ∈ Z`.
  have hpt_mem : ∀ V : V_inf, pt V ∈ Z := by
    intro V
    have hpt_idx : pt V (idx V) = 1 := by
      have hi0 : algebraMap A K (w (idx V)) ≠ 0 :=
        fun h => hidx_ne V (IsFractionRing.injective A K (by simpa using h))
      have heq : (⟨algebraMap A K (w (idx V)) / algebraMap A K (w (idx V)), hidx_mem V (idx V)⟩ : V.1) = 1 :=
        Subtype.ext (div_self hi0)
      change res V _ = 1
      rw [heq, map_one]
    have hpt_ne : pt V ≠ 0 := fun h => one_ne_zero (hpt_idx.symm.trans (congrFun h (idx V)))
    rw [hF (pt V) hpt_ne]
    intro f hf
    let i₀ := idx V
    let u : Fin m → V.1 := fun j =>
      ⟨algebraMap A K (w j) / algebraMap A K (w i₀), hidx_mem V j⟩
    let kToV : k →+* V.1 := RingHom.codRestrict (algebraMap k K) V.1.toSubring V.2.1
    have hfu_zero : MvPolynomial.eval₂ kToV u f = 0 := by
      apply Subtype.ext
      change ((MvPolynomial.eval₂ kToV u f : V.1) : K) = 0
      set D := f.totalDegree
      let P : A := ∑ d ∈ f.support,
        algebraMap k A (f.coeff d) * w i₀ ^ (D - ∑ j : Fin m, d j) * ∏ j : Fin m, w j ^ d j
      have hP_zero : P = 0 := by
        have hwP_zero : w i₀ * P = 0 := by
          refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun g0 => ?_).eq_zero
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv g0
          change g.ofConv (w i₀ * P) = 0
          rw [map_mul]
          by_cases hgi : g.ofConv (w i₀) = 0
          · rw [hgi, zero_mul]
          · suffices hPg : g.ofConv P = 0 by rw [hPg, mul_zero]
            let v_g : Fin m → k := (g.ofConv (w i₀))⁻¹ • ρ.toAutHom g v₀
            have hv_g_mem : v_g ∈ Z := hZ.smul_mem _ (inv_ne_zero hgi) _ (hZ_inv g v₀ hv₀)
            have hv_g_ne : v_g ≠ 0 := hZ.ne_zero v_g hv_g_mem
            have hf_vg : MvPolynomial.eval v_g f = 0 := (hF v_g hv_g_ne).mp hv_g_mem f hf
            have hPg_eq : g.ofConv P = g.ofConv (w i₀) ^ D * MvPolynomial.eval v_g f := by
              dsimp only [P]
              rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hdeg_le : ∑ j : Fin m, d j ≤ D := by
                have h1 : d.sum (fun _ n => n) ≤ D := f.le_totalDegree hd
                rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
              rw [map_mul, map_mul, AlgHom.commutes, map_pow, map_prod]
              simp_rw [map_pow, hw_eval]
              have hprod_vg : ∏ j : Fin m, v_g j ^ d j =
                  (g.ofConv (w i₀))⁻¹ ^ (∑ j : Fin m, d j) * ∏ j : Fin m, (ρ.toAutHom g v₀ j) ^ d j := by
                rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun j _ => ?_
                simp [v_g, mul_pow]
              rw [hprod_vg, hw_eval g i₀] at *
              have hpow : (ρ.toAutHom g v₀ i₀) ^ D * ((ρ.toAutHom g v₀ i₀)⁻¹) ^ (∑ j : Fin m, d j) =
                  (ρ.toAutHom g v₀ i₀) ^ (D - ∑ j : Fin m, d j) := by
                have hD_eq : D = (D - ∑ j : Fin m, d j) + ∑ j : Fin m, d j :=
                  (Nat.sub_add_cancel hdeg_le).symm
                conv_lhs => rw [hD_eq, pow_add, mul_assoc, ← mul_pow,
                  mul_inv_cancel₀ hgi, one_pow, mul_one]
              calc f.coeff d * ρ.toAutHom g v₀ i₀ ^ (D - ∑ j, d j) * ∏ j, ρ.toAutHom g v₀ j ^ d j
                  = f.coeff d * (ρ.toAutHom g v₀ i₀ ^ D * (ρ.toAutHom g v₀ i₀)⁻¹ ^ (∑ j, d j)) *
                      ∏ j, ρ.toAutHom g v₀ j ^ d j := by rw [hpow]
                _ = ρ.toAutHom g v₀ i₀ ^ D * (f.coeff d *
                      ((ρ.toAutHom g v₀ i₀)⁻¹ ^ (∑ j, d j) * ∏ j, ρ.toAutHom g v₀ j ^ d j)) := by ring
            rw [hPg_eq, hf_vg, mul_zero]
        exact (mul_eq_zero.mp hwP_zero).resolve_left (hidx_ne V)
      have hi0K : algebraMap A K (w i₀) ≠ 0 :=
        fun h => hidx_ne V (IsFractionRing.injective A K (by simpa using h))
      have hK_eq : algebraMap A K P =
          algebraMap A K (w i₀) ^ D * ((MvPolynomial.eval₂ kToV u f : V.1) : K) := by
        have hcoe_eval : ((MvPolynomial.eval₂ kToV u f : V.1) : K) =
            MvPolynomial.eval₂ (algebraMap k K) (fun j => (u j : K)) f := by
          have hcomp : V.1.subtype.comp (MvPolynomial.eval₂Hom kToV u) =
              MvPolynomial.eval₂Hom (algebraMap k K) (fun j => (u j : K)) := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp [kToV]
            · intro j; simp
          exact RingHom.congr_fun hcomp f
        rw [hcoe_eval, MvPolynomial.eval₂_eq']
        dsimp only [P]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdeg_le : ∑ j : Fin m, d j ≤ D := by
          have h1 : d.sum (fun _ n => n) ≤ D := f.le_totalDegree hd
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
        rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_prod]
        simp_rw [map_pow]
        have hprod_u : ∏ j : Fin m, (u j : K) ^ d j =
            (algebraMap A K (w i₀))⁻¹ ^ (∑ j : Fin m, d j) *
              ∏ j : Fin m, algebraMap A K (w j) ^ d j := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          change (algebraMap A K (w j) / algebraMap A K (w i₀)) ^ d j = _
          rw [div_eq_inv_mul, mul_pow]
        rw [hprod_u]
        have hpow : algebraMap A K (w i₀) ^ D * (algebraMap A K (w i₀))⁻¹ ^ (∑ j : Fin m, d j) =
            algebraMap A K (w i₀) ^ (D - ∑ j : Fin m, d j) := by
          have hD_eq : D = (D - ∑ j : Fin m, d j) + ∑ j : Fin m, d j :=
            (Nat.sub_add_cancel hdeg_le).symm
          conv_lhs => rw [hD_eq, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hi0K, one_pow, mul_one]
        calc algebraMap k K (f.coeff d) * algebraMap A K (w i₀) ^ (D - ∑ j, d j) *
              ∏ j, algebraMap A K (w j) ^ d j
            = algebraMap k K (f.coeff d) *
                (algebraMap A K (w i₀) ^ D * (algebraMap A K (w i₀))⁻¹ ^ (∑ j, d j)) *
                ∏ j, algebraMap A K (w j) ^ d j := by rw [hpow]
          _ = algebraMap A K (w i₀) ^ D * (algebraMap k K (f.coeff d) *
                ((algebraMap A K (w i₀))⁻¹ ^ (∑ j, d j) * ∏ j, algebraMap A K (w j) ^ d j)) := by ring
      rw [hP_zero, map_zero] at hK_eq
      exact (mul_eq_zero.mp hK_eq.symm).resolve_left (pow_ne_zero D hi0K)
    have hcomp : (res V).comp (MvPolynomial.eval₂Hom kToV u) = MvPolynomial.eval₂Hom (RingHom.id k) (pt V) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        exact hres_k V r
      · intro j
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        rfl
    have h1 := RingHom.congr_fun hcomp f
    change res V (MvPolynomial.eval₂ kToV u f) = MvPolynomial.eval (pt V) f at h1
    rw [← h1, hfu_zero, map_zero]
  -- Step B: Equivariance of `{ k · pt V | V : V_inf }` under `G(k)`.
  have hpt_equiv : ∀ (g : WithConv (A →ₐ[k] k)) (V : V_inf),
      ∃ (V' : V_inf) (c : k), c ≠ 0 ∧ ρ.toAutHom g (pt V) = c • pt V' := by
    intro g V
    let V' : V_inf := ⟨comapVal (leftFieldEquiv g) V.1, hcomap_mem g V.1 V.2⟩
    let i₀ := idx V
    let j₀ := idx V'
    have hi₀K : algebraMap A K (w i₀) ≠ 0 :=
      fun h => hidx_ne V (IsFractionRing.injective A K (by simpa using h))
    have hj₀K : algebraMap A K (w j₀) ≠ 0 :=
      fun h => hidx_ne V' (IsFractionRing.injective A K (by simpa using h))
    have hLg_mem : ∀ i : Fin m, leftFieldEquiv g (algebraMap A K (w i)) / algebraMap A K (w i₀) ∈ V.1 := by
      intro i
      rw [hleftField_alg, hleft_w g i, map_sum, div_eq_mul_inv, Finset.sum_mul]
      refine V.1.toSubring.sum_mem fun l _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc, ← div_eq_mul_inv]
      exact V.1.mul_mem _ _ (V.2.1 _) (hidx_mem V l)
    have hact_eq : ∀ i : Fin m,
        ρ.toAutHom g (pt V) i =
          res V ⟨leftFieldEquiv g (algebraMap A K (w i)) / algebraMap A K (w i₀), hLg_mem i⟩ := by
      intro i
      have hsum : ρ.toAutHom g (pt V) i =
          ∑ l : Fin m, g.ofConv (ρ.matrixCoeff b i l) * pt V l := by
        have hpt_sum : pt V = ∑ l : Fin m, pt V l • b l := by
          ext r
          rw [Finset.sum_apply, Finset.sum_eq_single r]
          · simp [b]
          · intro l _ hlr; simp [b, hlr.symm]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        conv_lhs => rw [hpt_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        have hcoeff : ρ.toAutHom g (b l) i = g.ofConv (ρ.matrixCoeff b i l) := by
          change (TensorProduct.rid k (Fin m → k))
            (g.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (b l))) i = _
          rw [ρ.coact_basis b l, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
          · simp [b, TensorProduct.rid_tmul]
          · intro r _ hri; simp [b, TensorProduct.rid_tmul, hri.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hcoeff, mul_comm]
      rw [hsum]
      have hVk : ∀ r : k, algebraMap k K r ∈ V.1 := V.2.1
      have heq_V : (⟨leftFieldEquiv g (algebraMap A K (w i)) / algebraMap A K (w i₀), hLg_mem i⟩ : V.1) =
          ∑ l : Fin m, (⟨algebraMap k K (g.ofConv (ρ.matrixCoeff b i l)), hVk _⟩ : V.1) *
            ⟨algebraMap A K (w l) / algebraMap A K (w i₀), hidx_mem V l⟩ := by
        apply V.1.subtype_injective
        simp only [map_sum, map_mul, ValuationSubring.subtype_apply]
        rw [hleftField_alg, hleft_w g i, map_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc, ← div_eq_mul_inv]
      rw [heq_V, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hres_k V]
    have hres_comp : ∀ (x : K) (hx : x ∈ V'.1),
        res V' ⟨x, hx⟩ = res V ⟨leftFieldEquiv g x, hx⟩ := by
      intro x hx
      let r := res V ⟨leftFieldEquiv g x, hx⟩
      have hnuV : leftFieldEquiv g x - algebraMap k K r ∈ V.1.nonunits := by
        have h0 : res V (⟨leftFieldEquiv g x, hx⟩ - ⟨algebraMap k K r, V.2.1 r⟩) = 0 := by
          rw [map_sub, hres_k V r, sub_self]
        exact (hres_ker V _).mp h0
      have hnuV' : x - algebraMap k K r ∈ V'.1.nonunits := by
        rw [mem_nonunits_comapVal, map_sub, hleftField_k]; exact hnuV
      have h0' : res V' (⟨x, hx⟩ - ⟨algebraMap k K r, V'.2.1 r⟩) = 0 := (hres_ker V' _).mpr hnuV'
      rw [map_sub, hres_k V' r, sub_eq_zero] at h0'
      exact h0'
    let c : k := res V ⟨leftFieldEquiv g (algebraMap A K (w j₀)) / algebraMap A K (w i₀), hLg_mem j₀⟩
    have hfactor : ∀ i : Fin m, ρ.toAutHom g (pt V) i = c * pt V' i := by
      intro i
      rw [hact_eq i]
      have hLgi : leftFieldEquiv g (algebraMap A K (w i)) / leftFieldEquiv g (algebraMap A K (w j₀)) ∈ V.1 := by
        have hmem' := hidx_mem V' i
        rw [mem_comapVal, map_div₀] at hmem'
        exact hmem'
      have hptV' : pt V' i =
          res V ⟨leftFieldEquiv g (algebraMap A K (w i)) / leftFieldEquiv g (algebraMap A K (w j₀)), hLgi⟩ := by
        dsimp only [pt]
        rw [hres_comp]
        congr 1; apply Subtype.ext; exact map_div₀ (leftFieldEquiv g) _ _
      rw [hptV']
      have hmul_V : (⟨leftFieldEquiv g (algebraMap A K (w i)) / algebraMap A K (w i₀), hLg_mem i⟩ : V.1) =
          ⟨leftFieldEquiv g (algebraMap A K (w j₀)) / algebraMap A K (w i₀), hLg_mem j₀⟩ *
          ⟨leftFieldEquiv g (algebraMap A K (w i)) / leftFieldEquiv g (algebraMap A K (w j₀)), hLgi⟩ := by
        apply Subtype.ext
        have hLg_j0 : leftFieldEquiv g (algebraMap A K (w j₀)) ≠ 0 :=
          (map_ne_zero _).mpr hj₀K
        change _ = (_ / _) * (_ / _)
        field_simp [hi₀K, hLg_j0]
      rw [hmul_V, map_mul]
    have hc0 : c ≠ 0 := by
      intro hc
      have h0 : ρ.toAutHom g (pt V) = 0 := by
        ext i; rw [hfactor i, hc, zero_mul]; rfl
      have hpt_ne : pt V ≠ 0 := hZ.ne_zero _ (hpt_mem V)
      exact hpt_ne ((ρ.toAutHom g).injective (h0.trans (map_zero _).symm))
    exact ⟨V', c, hc0, funext hfactor⟩
  -- Step C: Finite-index projective stabiliser in connected `G` equals all of `G(k)`.
  obtain ⟨V₀_raw, hV₀_raw⟩ := hne_V
  let V₀ : V_inf := ⟨V₀_raw, hV₀_raw⟩
  let v_star : Fin m → k := pt V₀
  have hv_star_mem : v_star ∈ Z := hpt_mem V₀
  have hv_star_ne : v_star ≠ 0 := hZ.ne_zero v_star hv_star_mem
  let w_star : Fin m → A := fun i => ∑ j : Fin m, ρ.matrixCoeff b i j * algebraMap k A (v_star j)
  have hw_star_eval : ∀ (g : WithConv (A →ₐ[k] k)) (i : Fin m),
      g.ofConv (w_star i) = ρ.toAutHom g v_star i := by
    intro g i
    dsimp only [w_star]
    rw [map_sum]
    have hv_sum : v_star = ∑ j : Fin m, v_star j • b j := by
      ext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp [b]
      · intro j _ hjl; simp [b, hjl.symm]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    conv_rhs => rw [hv_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AlgHom.commutes, map_smul, Pi.smul_apply, smul_eq_mul]
    have hcoeff : ρ.toAutHom g (b j) i = g.ofConv (ρ.matrixCoeff b i j) := by
      change (TensorProduct.rid k (Fin m → k))
        (g.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (b j))) i = _
      rw [ρ.coact_basis b j, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [b, TensorProduct.rid_tmul]
      · intro l _ hli; simp [b, TensorProduct.rid_tmul, hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hcoeff, mul_comm]; rfl
  have hcross_zero : ∀ i j : Fin m,
      w_star i * algebraMap k A (v_star j) - w_star j * algebraMap k A (v_star i) = 0 := by
    intro i j
    set f₀ : A := w_star i * algebraMap k A (v_star j) - w_star j * algebraMap k A (v_star i)
    by_contra hf₀
    have _ : Fintype V_inf := hfin_V.fintype
    let hit (V : V_inf) : Prop :=
      ∃ (g : WithConv (A →ₐ[k] k)) (c : k), c ≠ 0 ∧ ρ.toAutHom g v_star = c • pt V
    let S_hit : Finset V_inf := Finset.univ.filter hit
    choose g_hit c_hit hc_hit hhit_eq using fun V : { V : V_inf // V ∈ S_hit } =>
      (Finset.mem_filter.mp V.2).2
    let P : A := ∏ V : { V : V_inf // V ∈ S_hit }, leftTransAlgHom (g_hit V)⁻¹ f₀
    have hP_zero : P = 0 := by
      refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun g0 => ?_).eq_zero
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv g0
      change g.ofConv P = 0
      dsimp only [P]
      rw [map_prod]
      obtain ⟨V', c, hc0, hgv⟩ := hpt_equiv g V₀
      have hV'_hit : V' ∈ S_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ V', g, c, hc0, hgv⟩
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨V', hV'_hit⟩) ?_
      rw [hleft_eval]
      have hstab : ρ.toAutHom ((g_hit ⟨V', hV'_hit⟩)⁻¹ * g) v_star =
          (c / c_hit ⟨V', hV'_hit⟩) • v_star := by
        rw [map_mul]
        change (ρ.toAutHom (g_hit ⟨V', hV'_hit⟩)⁻¹) (ρ.toAutHom g v_star) = _
        rw [hgv, map_smul]
        have h1 : ρ.toAutHom (g_hit ⟨V', hV'_hit⟩)⁻¹ (pt V') =
            (c_hit ⟨V', hV'_hit⟩)⁻¹ • v_star := by
          apply (ρ.toAutHom (g_hit ⟨V', hV'_hit⟩)).injective
          rw [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
          change pt V' = (c_hit ⟨V', hV'_hit⟩)⁻¹ • ρ.toAutHom (g_hit ⟨V', hV'_hit⟩) v_star
          rw [hhit_eq ⟨V', hV'_hit⟩, smul_smul, inv_mul_cancel₀ (hc_hit ⟨V', hV'_hit⟩), one_smul]
        rw [h1, smul_smul, div_eq_mul_inv]
      dsimp only [f₀]
      rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
        hw_star_eval, hw_star_eval, hstab, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      change (c / c_hit ⟨V', hV'_hit⟩ * v_star i) * v_star j -
        (c / c_hit ⟨V', hV'_hit⟩ * v_star j) * v_star i = 0
      ring
    rw [Finset.prod_eq_zero_iff] at hP_zero
    obtain ⟨V, _, hV0⟩ := hP_zero
    have hinj : Function.Injective (leftTransAlgHom (g_hit V)⁻¹) := (leftEquiv (g_hit V)⁻¹).injective
    exact hf₀ (hinj (hV0.trans (map_zero _).symm))
  refine ⟨v_star, hv_star_mem, fun g => ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, v_star j₀ ≠ 0 := Function.ne_iff.mp hv_star_ne
  let c : k := ρ.toAutHom g v_star j₀ / v_star j₀
  have hvec : ρ.toAutHom g v_star = c • v_star := by
    ext i
    have h0 := congrArg g.ofConv (hcross_zero i j₀)
    rw [map_zero, map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      hw_star_eval, hw_star_eval, sub_eq_zero] at h0
    change ρ.toAutHom g v_star i = (ρ.toAutHom g v_star j₀ / v_star j₀) * v_star i
    rw [div_mul_eq_mul_div, eq_div_iff hj₀]
    exact h0
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hvec
    exact hv_star_ne ((ρ.toAutHom g).injective (hvec.trans (map_zero _).symm))
  exact ⟨c, hc0, hvec⟩

end OneDimBorel

end GroupScheme

end AlgebraicGeometry

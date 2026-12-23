/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.GIT.BorelCentralisers

/-!
# The Kostant–Rosenlicht theorem

* `dualComodule`: the contragredient of a comodule on `k^m`.
* `kostant_rosenlicht`: orbits of a connected unipotent group acting linearly on `k^m` are closed.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Dual Comodule and the Kostant–Rosenlicht Theorem -/

section DualComoduleAndKostantRosenlicht

/-- The **contragredient (dual) comodule** `ρ* : Comodule k A (Fin m → k)` of a finite-dimensional
comodule `ρ : Comodule k A (Fin m → k)`: its matrix coefficients are `S(M_{ji})`, so on `k`-points
`(dualComodule ρ).toAutHom g φ ⬝ᵥ ρ.toAutHom g v = φ ⬝ᵥ v`. -/
noncomputable def dualComodule {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) : Comodule k A (Fin m → k) :=
  let b := Pi.basisFun k (Fin m)
  let M : Matrix (Fin m) (Fin m) A := Matrix.of fun i j => ρ.matrixCoeff b i j
  comoduleOfMatrix (Matrix.of fun i j => HopfAlgebra.antipode k (ρ.matrixCoeff b j i))
    (fun i j => by
      change Coalgebra.counit (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b j i)) =
        if i = j then 1 else 0
      have hS : Coalgebra.counit (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b j i)) =
          Coalgebra.counit (R := k) (ρ.matrixCoeff b j i) :=
        LinearMap.congr_fun (HopfAlgebra.counit_comp_antipode (R := k) (A := A)) (ρ.matrixCoeff b j i)
      rw [hS, ρ.counit_matrixCoeff b j i]
      by_cases hij : i = j <;> simp [hij, eq_comm])
    (fun i j => by
      change Coalgebra.comul (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b j i)) =
        ∑ l : Fin m, HopfAlgebra.antipode k (ρ.matrixCoeff b l i) ⊗ₜ[k]
          HopfAlgebra.antipode k (ρ.matrixCoeff b j l)
      let M_S : Matrix (Fin m) (Fin m) A := M.map (HopfAlgebra.antipodeAlgHom k A).toRingHom
      have hM_mul_MS : M * M_S = 1 := by
        ext a c
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hanti := LinearMap.congr_fun
          (congrArg WithConv.ofConv (LinearMap.id_mul_antipode (R := k) (C := A))) (ρ.matrixCoeff b a c)
        have h1 : (WithConv.toConv (LinearMap.id (R := k) (M := A)) *
            WithConv.toConv (HopfAlgebra.antipode k (A := A))).ofConv (ρ.matrixCoeff b a c) =
            ∑ l : Fin m, ρ.matrixCoeff b a l * HopfAlgebra.antipode k (ρ.matrixCoeff b l c) := by
          rw [LinearMap.convMul_def]
          change (LinearMap.mul' k A)
            ((TensorProduct.map LinearMap.id (HopfAlgebra.antipode k))
              (Coalgebra.comul (R := k) (ρ.matrixCoeff b a c))) = _
          rw [ρ.comul_matrixCoeff b a c, map_sum, map_sum]
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply]
        rw [h1] at hanti
        have h2 : (1 : WithConv (A →ₗ[k] A)).ofConv (ρ.matrixCoeff b a c) =
            algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff b a c)) := rfl
        rw [h2, ρ.counit_matrixCoeff b a c] at hanti
        simpa [M, M_S, Matrix.map_apply] using hanti
      have hMS_mul_M : M_S * M = 1 := by
        ext a c
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hanti := LinearMap.congr_fun
          (congrArg WithConv.ofConv (LinearMap.antipode_mul_id (R := k) (C := A))) (ρ.matrixCoeff b a c)
        have h1 : (WithConv.toConv (HopfAlgebra.antipode k (A := A)) *
            WithConv.toConv (LinearMap.id (R := k) (M := A))).ofConv (ρ.matrixCoeff b a c) =
            ∑ l : Fin m, HopfAlgebra.antipode k (ρ.matrixCoeff b a l) * ρ.matrixCoeff b l c := by
          rw [LinearMap.convMul_def]
          change (LinearMap.mul' k A)
            ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
              (Coalgebra.comul (R := k) (ρ.matrixCoeff b a c))) = _
          rw [ρ.comul_matrixCoeff b a c, map_sum, map_sum]
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply]
        rw [h1] at hanti
        have h2 : (1 : WithConv (A →ₗ[k] A)).ofConv (ρ.matrixCoeff b a c) =
            algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff b a c)) := rfl
        rw [h2, ρ.counit_matrixCoeff b a c] at hanti
        simpa [M, M_S, Matrix.map_apply] using hanti
      let ΔM : Matrix (Fin m) (Fin m) (A ⊗[k] A) := M.map (Bialgebra.comulAlgHom k A).toRingHom
      let ΔMS : Matrix (Fin m) (Fin m) (A ⊗[k] A) := M_S.map (Bialgebra.comulAlgHom k A).toRingHom
      let inclL : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeLeft
      let inclR : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeRight
      let L : Matrix (Fin m) (Fin m) (A ⊗[k] A) := M.map inclL.toRingHom
      let R_mat : Matrix (Fin m) (Fin m) (A ⊗[k] A) := M.map inclR.toRingHom
      let LS : Matrix (Fin m) (Fin m) (A ⊗[k] A) := M_S.map inclL.toRingHom
      let RS : Matrix (Fin m) (Fin m) (A ⊗[k] A) := M_S.map inclR.toRingHom
      have hΔM_eq : ΔM = L * R_mat := by
        ext a c
        change Coalgebra.comul (R := k) (ρ.matrixCoeff b a c) =
          ∑ l : Fin m, inclL (ρ.matrixCoeff b a l) * inclR (ρ.matrixCoeff b l c)
        rw [ρ.comul_matrixCoeff b a c]
        refine Finset.sum_congr rfl fun l _ => ?_
        change ρ.matrixCoeff b a l ⊗ₜ[k] ρ.matrixCoeff b l c =
          (ρ.matrixCoeff b a l ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] ρ.matrixCoeff b l c)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hΔ_inv : ΔMS * ΔM = 1 := by
        rw [← Matrix.map_mul, hMS_mul_M, Matrix.map_one _ (map_zero _) (map_one _)]
      have hL_inv : L * LS = 1 := by
        rw [← Matrix.map_mul, hM_mul_MS, Matrix.map_one _ (map_zero _) (map_one _)]
      have hR_inv : R_mat * RS = 1 := by
        rw [← Matrix.map_mul, hM_mul_MS, Matrix.map_one _ (map_zero _) (map_one _)]
      have hΔMS_eq : ΔMS = RS * LS := by
        calc ΔMS = ΔMS * 1 := (Matrix.mul_one _).symm
          _ = ΔMS * ((L * (R_mat * RS)) * LS) := by rw [hR_inv, Matrix.mul_one L, hL_inv]
          _ = (ΔMS * (L * R_mat)) * (RS * LS) := by simp [Matrix.mul_assoc]
          _ = (ΔMS * ΔM) * (RS * LS) := by rw [← hΔM_eq]
          _ = RS * LS := by rw [hΔ_inv, Matrix.one_mul]
      have hEntry := congrFun (congrFun hΔMS_eq j) i
      change Coalgebra.comul (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b j i)) =
        ∑ l : Fin m, inclR (HopfAlgebra.antipode k (ρ.matrixCoeff b j l)) *
          inclL (HopfAlgebra.antipode k (ρ.matrixCoeff b l i)) at hEntry
      rw [hEntry]
      refine Finset.sum_congr rfl fun l _ => ?_
      change ((1 : A) ⊗ₜ[k] HopfAlgebra.antipode k (ρ.matrixCoeff b j l)) *
          (HopfAlgebra.antipode k (ρ.matrixCoeff b l i) ⊗ₜ[k] (1 : A)) =
        HopfAlgebra.antipode k (ρ.matrixCoeff b l i) ⊗ₜ[k] HopfAlgebra.antipode k (ρ.matrixCoeff b j l)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])

omit [IsAlgClosed k] in
/-- On `k`-points, `(dualComodule ρ).toAutHom g φ ⬝ᵥ v = φ ⬝ᵥ ρ.toAutHom g⁻¹ v`. -/
lemma dualComodule_toAutHom_dotProduct {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (g : WithConv (A →ₐ[k] k))
    (φ v : Fin m → k) :
    dotProduct ((dualComodule ρ).toAutHom g φ) v = dotProduct φ (ρ.toAutHom g⁻¹ v) := by
  let b := Pi.basisFun k (Fin m)
  simp only [dotProduct]
  have h1 : ∀ i : Fin m, (dualComodule ρ).toAutHom g φ i =
      ∑ j : Fin m, g.ofConv (HopfAlgebra.antipode k (ρ.matrixCoeff b j i)) * φ j := fun i => by
    rw [dualComodule, comoduleOfMatrix_toAutHom_apply]; rfl
  have h2 : ∀ j : Fin m, ρ.toAutHom g⁻¹ v j =
      ∑ i : Fin m, (g⁻¹).ofConv (ρ.matrixCoeff b j i) * v i := fun j => by
    rw [← eval_orbitCoord ρ v g⁻¹ j, orbitCoord, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hS : ∀ i j : Fin m, g.ofConv (HopfAlgebra.antipode k (ρ.matrixCoeff b j i)) =
      (g⁻¹).ofConv (ρ.matrixCoeff b j i) := fun i j => rfl
  calc ∑ i : Fin m, (dualComodule ρ).toAutHom g φ i * v i
      = ∑ i : Fin m, (∑ j : Fin m, (g⁻¹).ofConv (ρ.matrixCoeff b j i) * φ j) * v i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1 i]; rfl
    _ = ∑ i : Fin m, ∑ j : Fin m, φ j * ((g⁻¹).ofConv (ρ.matrixCoeff b j i) * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin m, ∑ i : Fin m, φ j * ((g⁻¹).ofConv (ρ.matrixCoeff b j i) * v i) :=
          Finset.sum_comm
    _ = ∑ j : Fin m, φ j * ρ.toAutHom g⁻¹ v j := by
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, h2 j]

omit [IsAlgClosed k] in
/-- Pairing invariance of `dualComodule`: `dotProduct (ρ* g φ) (ρ g v) = dotProduct φ v`. -/
lemma dualComodule_dotProduct_invariant {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m : ℕ} (ρ : Comodule k A (Fin m → k)) (g : WithConv (A →ₐ[k] k))
    (φ v : Fin m → k) :
    dotProduct ((dualComodule ρ).toAutHom g φ) (ρ.toAutHom g v) = dotProduct φ v := by
  rw [dualComodule_toAutHom_dotProduct]
  have h : ρ.toAutHom g⁻¹ (ρ.toAutHom g v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [h]

/-- **Kostant–Rosenlicht Theorem**: every orbit of a connected unipotent affine algebraic group
`U = Spec C` over `k = k̄` acting linearly on `k^m` via a comodule `ρ : Comodule k C (Fin m → k)`
is Zariski-closed in `k^m`: any `z ∈ k^m` lying in the Zariski closure of `U(k) · w₀` already
lies in `U(k) · w₀`. -/
theorem kostant_rosenlicht {C : Type u} [CommRing C] [IsDomain C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] (hU : IsUnipotent k (Spec[k] C))
    {m : ℕ} (ρ : Comodule k C (Fin m → k)) (w₀ : Fin m → k)
    (z : Fin m → k)
    (hz : ∀ p : MvPolynomial (Fin m) k,
      (∀ u : WithConv (C →ₐ[k] k), MvPolynomial.eval (ρ.toAutHom u w₀) p = 0) →
      MvPolynomial.eval z p = 0) :
    ∃ u : WithConv (C →ₐ[k] k), ρ.toAutHom u w₀ = z := by
  classical
  -- Step 1: Build the inverse-orbit comorphism `evMap : k[X_1,...,X_m] →ₐ[k] C` whose evaluation
  -- at `u ∈ U(k)` is `eval (ρ.toAutHom u⁻¹ w₀) p` (so `rightTransAlgHom g` corresponds to `ρ(g⁻¹)`).
  let b := Pi.basisFun k (Fin m)
  let evMap : MvPolynomial (Fin m) k →ₐ[k] C :=
    MvPolynomial.aeval fun i : Fin m =>
      ∑ j : Fin m, w₀ j • HopfAlgebra.antipode k (ρ.matrixCoeff b i j)
  have hevMap_eval : ∀ (u : WithConv (C →ₐ[k] k)) (p : MvPolynomial (Fin m) k),
      u.ofConv (evMap p) = MvPolynomial.eval (ρ.toAutHom u⁻¹ w₀) p := fun u p => by
    have hcomp : u.ofConv.comp evMap = MvPolynomial.aeval (ρ.toAutHom u⁻¹ w₀) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, evMap, MvPolynomial.aeval_X, map_sum, map_smul, smul_eq_mul]
      change ∑ j : Fin m, w₀ j * (u⁻¹).ofConv (ρ.matrixCoeff b i j) = ρ.toAutHom u⁻¹ w₀ i
      rw [← eval_orbitCoord ρ w₀ u⁻¹ i, orbitCoord, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
    exact AlgHom.congr_fun hcomp p
  -- Right translation `rightTransAlgHom g` on `evMap p` equals `evMap` of a linear substitution.
  have hright_evMap : ∀ (g : WithConv (C →ₐ[k] k)) (p : MvPolynomial (Fin m) k),
      ∃ q : MvPolynomial (Fin m) k,
        rightTransAlgHom g (evMap p) = evMap q ∧
        ∀ x : Fin m → k, MvPolynomial.eval x q = MvPolynomial.eval (ρ.toAutHom g⁻¹ x) p := by
    intro g p
    let subst : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m) k :=
      MvPolynomial.aeval fun i : Fin m =>
        ∑ j : Fin m, (g⁻¹).ofConv (ρ.matrixCoeff b i j) • MvPolynomial.X j
    have hsubst_eval : ∀ (x : Fin m → k) (r : MvPolynomial (Fin m) k),
        MvPolynomial.eval x (subst r) = MvPolynomial.eval (ρ.toAutHom g⁻¹ x) r := fun x r => by
      have hcomp : (MvPolynomial.aeval x).comp subst = MvPolynomial.aeval (ρ.toAutHom g⁻¹ x) := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, subst, MvPolynomial.aeval_X, map_sum, map_smul, smul_eq_mul]
        rw [← eval_orbitCoord ρ x g⁻¹ i, orbitCoord, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact AlgHom.congr_fun hcomp r
    refine ⟨subst p, ?_, fun x => hsubst_eval x p⟩
    have hnil : IsNilpotent (rightTransAlgHom g (evMap p) - evMap (subst p)) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let h : WithConv (C →ₐ[k] k) := WithConv.toConv φ
      rw [map_sub, sub_eq_zero]
      have h1 := AlgHom.congr_fun (comp_rightTransAlgHom h g) (evMap p)
      change (h.ofConv.comp (rightTransAlgHom g)) (evMap p) = h.ofConv (evMap (subst p))
      rw [h1, hevMap_eval, hevMap_eval, hsubst_eval, mul_inv_rev, map_mul, mul_apply_eq_comp]
    exact sub_eq_zero.mp hnil.eq_zero
  -- Step 2: Factor `evMap` through `R := evMap.range ⊆ C` and apply `exists_basicOpen_subset_range_algHom`.
  let R : Subalgebra k C := evMap.range
  have _ : IsDomain R := inferInstance
  have _ : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective evMap.rangeRestrict evMap.rangeRestrict_surjective
  obtain ⟨hR, hhR_ne, hlift⟩ := exists_basicOpen_subset_range_algHom R.val Subtype.val_injective
  -- Step 3: Define the boundary-vanishing ideal `J ⊆ R` (inside `C`) and show `hR ∈ J`, `J ≠ ⊥`,
  -- and `J` is invariant under `rightTransAlgHom g` for every `g ∈ U(k)`.
  let Z_bdry : Set (Fin m → k) :=
    { x | (∀ p : MvPolynomial (Fin m) k, evMap p = 0 → MvPolynomial.eval x p = 0) ∧
          ¬ ∃ u : WithConv (C →ₐ[k] k), ρ.toAutHom u w₀ = x }
  have hev_ker_iff : ∀ p : MvPolynomial (Fin m) k,
      evMap p = 0 ↔ ∀ u : WithConv (C →ₐ[k] k), MvPolynomial.eval (ρ.toAutHom u w₀) p = 0 := fun p => by
    constructor
    · intro hp u
      have := hevMap_eval u⁻¹ p
      rw [inv_inv, hp, map_zero] at this
      exact this.symm
    · intro hall
      have hnil : IsNilpotent (evMap p) :=
        isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => by
          change (WithConv.toConv φ).ofConv (evMap p) = 0
          rw [hevMap_eval]; exact hall _
      exact hnil.eq_zero
  have hpoint_to_R : ∀ x : Fin m → k,
      (∀ p : MvPolynomial (Fin m) k, evMap p = 0 → MvPolynomial.eval x p = 0) →
      ∃ ψ : R →ₐ[k] k, ∀ p : MvPolynomial (Fin m) k,
        ψ ⟨evMap p, ⟨p, rfl⟩⟩ = MvPolynomial.eval x p := fun x hx => by
    have hker : RingHom.ker evMap.rangeRestrict.toRingHom ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
      intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      exact hx p (congrArg Subtype.val hp)
    let ψ : R →ₐ[k] k :=
      (Ideal.Quotient.liftₐ (RingHom.ker evMap.rangeRestrict.toRingHom) (MvPolynomial.aeval x)
        (fun p hp => hker hp)).comp
        (Ideal.quotientKerAlgEquivOfSurjective (f := evMap.rangeRestrict)
          evMap.rangeRestrict_surjective).symm.toAlgHom
    refine ⟨ψ, fun p => ?_⟩
    have h1 : (Ideal.quotientKerAlgEquivOfSurjective (f := evMap.rangeRestrict)
        evMap.rangeRestrict_surjective).symm ⟨evMap p, ⟨p, rfl⟩⟩ = Ideal.Quotient.mk _ p := by
      apply (Ideal.quotientKerAlgEquivOfSurjective (f := evMap.rangeRestrict)
        evMap.rangeRestrict_surjective).injective
      rw [AlgEquiv.apply_symm_apply]; rfl
    change Ideal.Quotient.liftₐ (RingHom.ker evMap.rangeRestrict.toRingHom) (MvPolynomial.aeval x)
      (fun p hp => hker hp)
      ((Ideal.quotientKerAlgEquivOfSurjective (f := evMap.rangeRestrict)
        evMap.rangeRestrict_surjective).symm ⟨evMap p, ⟨p, rfl⟩⟩) = MvPolynomial.eval x p
    rw [h1]; rfl
  -- Define `J_C : Submodule k C` as the image in `C` of functions in `R` vanishing on `Z_bdry`.
  let J_C : Submodule k C :=
    { carrier := { c : C | ∃ p : MvPolynomial (Fin m) k, evMap p = c ∧
        ∀ x ∈ Z_bdry, MvPolynomial.eval x p = 0 }
      add_mem' := by
        rintro _ _ ⟨p₁, rfl, hp₁⟩ ⟨p₂, rfl, hp₂⟩
        exact ⟨p₁ + p₂, map_add _ _ _, fun x hx => by rw [map_add, hp₁ x hx, hp₂ x hx, add_zero]⟩
      zero_mem' := ⟨0, map_zero _, fun _ _ => map_zero _⟩
      smul_mem' := by
        rintro a _ ⟨p, rfl, hp⟩
        exact ⟨a • p, map_smul _ _ _, fun x hx => by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, hp x hx, mul_zero]⟩ }
  -- Show `hR.1 ∈ J_C` (and `hR.1 ≠ 0`), so `J_C ≠ ⊥`.
  have hhR_mem : hR.1 ∈ J_C := by
    obtain ⟨p₀, hp₀⟩ := hR.2
    refine ⟨p₀, hp₀, fun x ⟨hx_cl, hx_nmem⟩ => ?_⟩
    by_contra hne
    obtain ⟨ψ, hψ⟩ := hpoint_to_R x hx_cl
    have hψ_hR : ψ hR ≠ 0 := by
      have h1 : hR = ⟨evMap p₀, ⟨p₀, rfl⟩⟩ := Subtype.ext hp₀.symm
      rw [h1, hψ p₀]; exact hne
    obtain ⟨uAlg, huAlg⟩ := hlift ψ hψ_hR
    let u : WithConv (C →ₐ[k] k) := WithConv.toConv uAlg
    apply hx_nmem
    refine ⟨u⁻¹, funext fun i => ?_⟩
    have h1 := AlgHom.congr_fun huAlg ⟨evMap (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩⟩
    change u.ofConv (evMap (MvPolynomial.X i)) = ψ ⟨evMap (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩⟩ at h1
    rw [hevMap_eval, hψ, MvPolynomial.eval_X, MvPolynomial.eval_X] at h1
    exact h1
  have hhR_val_ne : hR.1 ≠ 0 := fun h => hhR_ne (Subtype.ext h)
  -- Show `J_C` is `rightTransAlgHom g`-invariant for every `g ∈ U(k)`.
  have hJC_inv : ∀ (g : WithConv (C →ₐ[k] k)), ∀ c ∈ J_C, rightTransAlgHom g c ∈ J_C := by
    rintro g _ ⟨p, rfl, hp⟩
    obtain ⟨q, hq_eq, hq_eval⟩ := hright_evMap g p
    refine ⟨q, hq_eq.symm, fun x ⟨hx_cl, hx_nmem⟩ => ?_⟩
    rw [hq_eval x]
    apply hp (ρ.toAutHom g⁻¹ x)
    refine ⟨fun r hr => ?_, fun ⟨u, hu⟩ => hx_nmem ⟨g * u, ?_⟩⟩
    · obtain ⟨r', hr'_eq, hr'_eval⟩ := hright_evMap g r
      rw [← hr'_eval x]
      exact hx_cl r' (by rw [← hr'_eq, hr, map_zero])
    · rw [map_mul, mul_apply_eq_comp, hu, ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel, map_one]; rfl
  -- Step 4: Embed `hR.1 ∈ J_C` in a finite-dim subcomodule `W₀ ⊆ regularComodule k C` and apply Kolchin.
  obtain ⟨W₀, hW₀_fin, hW₀_mem⟩ := (regularComodule k C).exists_fg_subcomodule_containing ({hR.1} : Finset C)
  have _ : FiniteDimensional k W₀.toSubmodule := hW₀_fin
  let W₁ : Submodule k W₀.toSubmodule := J_C.comap W₀.toSubmodule.subtype
  let instW₁ : AddCommGroup W₁ := Submodule.addCommGroup W₁
  have _ : FiniteDimensional k W₁ := inferInstance
  have _ : Nontrivial W₁ := by
    refine ⟨⟨⟨⟨hR.1, hW₀_mem hR.1 (Finset.mem_singleton_self hR.1)⟩, hhR_mem⟩, 0, fun h => ?_⟩⟩
    exact hhR_val_ne (congrArg (fun t : W₁ => t.1.1) h)
  have hW₁_inv : ∀ (g : WithConv (C →ₐ[k] k)) (w : W₁), W₀.toComodule.toAutHom g w.1 ∈ W₁ := fun g w => by
    change ((W₀.toComodule.toAutHom g w.1) : C) ∈ J_C
    rw [regularSubcomodule_toAutHom_apply]
    exact hJC_inv g w.1.1 w.2
  let actW₁ : WithConv (C →ₐ[k] k) →* (W₁ ≃ₗ[k] W₁) :=
    { toFun := fun g =>
        LinearEquiv.ofLinearMap
          { toFun := fun w => ⟨W₀.toComodule.toAutHom g w.1, hW₁_inv g w⟩
            map_add' := fun u v => Subtype.ext (map_add _ _ _)
            map_smul' := fun c u => Subtype.ext (map_smul _ _ _) }
          { toFun := fun w => ⟨W₀.toComodule.toAutHom g⁻¹ w.1, hW₁_inv g⁻¹ w⟩
            map_add' := fun u v => Subtype.ext (map_add _ _ _)
            map_smul' := fun c u => Subtype.ext (map_smul _ _ _) }
          (LinearMap.ext fun w => Subtype.ext (by
            change W₀.toComodule.toAutHom g (W₀.toComodule.toAutHom g⁻¹ w.1) = w.1
            rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl))
          (LinearMap.ext fun w => Subtype.ext (by
            change W₀.toComodule.toAutHom g⁻¹ (W₀.toComodule.toAutHom g w.1) = w.1
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl))
      map_one' := LinearEquiv.ext fun w => Subtype.ext (by
        change W₀.toComodule.toAutHom 1 w.1 = w.1; rw [map_one]; rfl)
      map_mul' := fun g₁ g₂ => LinearEquiv.ext fun w => Subtype.ext (by
        change W₀.toComodule.toAutHom (g₁ * g₂) w.1 = W₀.toComodule.toAutHom g₁ (W₀.toComodule.toAutHom g₂ w.1)
        rw [map_mul]; rfl) }
  have hS_unip : ∀ f ∈ Set.range actW₁, IsUnipotentElem f := by
    rintro _ ⟨g, rfl⟩
    have hg_unip : IsUnipotentPoint g := (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := C)).mp hU g
    have hW₀_unip : IsUnipotentElem (W₀.toComodule.toAutHom g) :=
      (isUnipotentPoint_iff_forall_subcomodule g).mp hg_unip W₀
    obtain ⟨N, hN⟩ := hW₀_unip
    let g₁ : Module.End k W₁ := (actW₁ g).toLinearMap
    let f₁ : Module.End k W₁ := (actW₁ g).toLinearMap - 1
    let g₀ : Module.End k W₀.toSubmodule := (W₀.toComodule.toAutHom g).toLinearMap
    let f₀ : Module.End k W₀.toSubmodule := (W₀.toComodule.toAutHom g).toLinearMap - 1
    have hpow : ∀ (n : ℕ) (w : W₁), ((f₁ ^ n) w).1 = (f₀ ^ n) w.1 := fun n => by
      induction n with
      | zero => intro w; rfl
      | succ n ih =>
        intro w
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        have hstep : (f₁ ((f₁ ^ n) w)).1 = W₀.toComodule.toAutHom g ((f₁ ^ n) w).1 - ((f₁ ^ n) w).1 := rfl
        have hstep₀ : f₀ ((f₀ ^ n) w.1) = W₀.toComodule.toAutHom g ((f₀ ^ n) w.1) - (f₀ ^ n) w.1 := rfl
        rw [hstep, hstep₀, ih w]
    refine ⟨N, LinearMap.ext fun w => Subtype.ext ?_⟩
    change ((f₁ ^ N) w).1 = 0
    rw [hpow N w]
    exact LinearMap.congr_fun hN w.1
  obtain ⟨fW, hfW_ne, hfW_fix⟩ := kolchin_exists_common_fixed_vec (k := k) (V := W₁)
    (S := Set.range actW₁)
    (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, map_mul actW₁ g₁ g₂⟩)
    hS_unip
  -- `f := fW.1.1 ∈ J_C` is nonzero and fixed by `rightTransAlgHom g` for all `g`, hence a nonzero scalar.
  let f : C := fW.1.1
  have hf_ne : f ≠ 0 := fun h => hfW_ne (Subtype.ext (Subtype.ext h))
  have hf_fix : ∀ g : WithConv (C →ₐ[k] k), rightTransAlgHom g f = f := fun g => by
    have h1 := congrArg (fun t : W₁ => t.1.1) (hfW_fix (actW₁ g) ⟨g, rfl⟩)
    change ((W₀.toComodule.toAutHom g fW.1) : C) = f at h1
    rwa [regularSubcomodule_toAutHom_apply] at h1
  let c₀ : k := (1 : WithConv (C →ₐ[k] k)).ofConv f
  have hf_eq_scalar : f = algebraMap k C c₀ := by
    have hnil : IsNilpotent (f - algebraMap k C c₀) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let g : WithConv (C →ₐ[k] k) := WithConv.toConv φ
      rw [map_sub, AlgHom.commutes, sub_eq_zero]
      have h1 := AlgHom.congr_fun (comp_rightTransAlgHom (1 : WithConv (C →ₐ[k] k)) g) f
      change (1 : WithConv (C →ₐ[k] k)).ofConv (rightTransAlgHom g f) = (1 * g).ofConv f at h1
      rw [one_mul, hf_fix g] at h1
      exact h1.symm
    exact sub_eq_zero.mp hnil.eq_zero
  have hc₀_ne : c₀ ≠ 0 := fun h0 => hf_ne (by rw [hf_eq_scalar, h0, map_zero])
  -- Since `f ∈ J_C`, `p` with `evMap p = f = algebraMap k C c₀` vanishes on `Z_bdry`, yet `eval x p = c₀ ≠ 0`.
  obtain ⟨pf, hpf_eq, hpf_Z⟩ := fW.2
  have hpf_eq' : evMap pf = f := hpf_eq
  by_contra hz_nmem
  have hz_bdry : z ∈ Z_bdry := ⟨fun p hp => hz p ((hev_ker_iff p).mp hp), hz_nmem⟩
  have hpf_diff : evMap (pf - MvPolynomial.C c₀) = 0 := by
    rw [map_sub, hpf_eq', MvPolynomial.aeval_C, hf_eq_scalar, sub_self]
  have hz_c₀ : MvPolynomial.eval z (pf - MvPolynomial.C c₀) = 0 := hz_bdry.1 _ hpf_diff
  rw [map_sub, MvPolynomial.eval_C, hpf_Z z hz_bdry, zero_sub, neg_eq_zero] at hz_c₀
  exact hc₀_ne hz_c₀

end DualComoduleAndKostantRosenlicht

end GroupScheme

end AlgebraicGeometry

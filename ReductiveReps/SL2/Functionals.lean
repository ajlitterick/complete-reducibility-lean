/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Representations
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.AdjoinRoot

/-!
# The action of linear functionals on a comodule

Let `ρ` be a comodule for a Hopf algebra `A` over a field `k`. A linear functional `f` on `A` acts on `V` by `(id ⊗ f) ∘ ρ`
(`Comodule.ac`), and convolution of functionals becomes composition (`Comodule.ac_mul`).

A point of the group with values in a `k`-algebra `R` is often a sum `∑ᵢ fᵢ(·) rᵢ` with functionals `fᵢ` and `rᵢ ∈ R` (`Comodule.sm`). An identity
between products of such points gives identities between the operators of the `fᵢ`, when we apply a linear functional on `R`
(`Comodule.acR`).

The file also has the coordinate functionals `cf` on `k[X] ⧸ (g)` for a monic polynomial `g`.
-/

open TensorProduct

namespace AlgebraicGeometry

namespace GroupScheme

namespace Comodule

variable {k A V R : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [AddCommGroup V] [Module k V] [CommRing R] [Algebra k R]

/-- The operator of a linear functional on `A`. -/
noncomputable def ac (ρ : Comodule k A V) (f : A →ₗ[k] k) : Module.End k V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ f.lTensor V ∘ₗ ρ.coact

theorem ac_counit (ρ : Comodule k A V) : ρ.ac Coalgebra.counit = 1 := ρ.counit

theorem ac_mul (ρ : Comodule k A V) (f g : A →ₗ[k] k) : ρ.ac (WithConv.toConv f * WithConv.toConv g).ofConv = ρ.ac f * ρ.ac g := by
  ext v
  have hco := LinearMap.congr_fun ρ.coassoc v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hco
  let F : V ⊗[k] (A ⊗[k] A) →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ (LinearMap.mul' k k ∘ₗ TensorProduct.map f g).lTensor V
  have hF := congrArg F hco
  have hR : F ((Coalgebra.comul (R := k) (A := A)).lTensor V (ρ.coact v)) = ρ.ac (WithConv.toConv f * WithConv.toConv g).ofConv v := by
    dsimp [F, ac]
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  have hL : F ((TensorProduct.assoc k V A A) ((ρ.coact.rTensor A) (ρ.coact v))) = ρ.ac f (ρ.ac g v) := by
    have h2 : F ∘ₗ (TensorProduct.assoc k V A A).toLinearMap ∘ₗ ρ.coact.rTensor A =
        ρ.ac f ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ g.lTensor V := by
      apply TensorProduct.ext'
      intro w b
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, map_smul, ac]
      generalize ρ.coact w = z
      induction z using TensorProduct.inductionOn with
      | tmul u a =>
        simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul, mul_smul]
        exact smul_comm _ _ _
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, smul_add, hx, hy]
    exact LinearMap.congr_fun h2 (ρ.coact v)
  exact hR.symm.trans (hF.symm.trans hL)

/-- The function `a ↦ f(a) r`. -/
noncomputable def sm (f : A →ₗ[k] k) (r : R) : WithConv (A →ₗ[k] R) := WithConv.toConv (f.smulRight r)

theorem sm_mul (f g : A →ₗ[k] k) (r s : R) : sm f r * sm g s = sm (WithConv.toConv f * WithConv.toConv g).ofConv (r * s) := by
  apply WithConv.ofConv_injective
  ext a
  change LinearMap.mul' k R (TensorProduct.map (f.smulRight r) (g.smulRight s) (Coalgebra.comul a)) =
    LinearMap.mul' k k (TensorProduct.map f g (Coalgebra.comul a)) • (r * s)
  generalize Coalgebra.comul (R := k) a = z
  induction z with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, add_smul]
  | tmul x y => simp [smul_smul, mul_comm]

/-- The operators which come from an `R`-valued function on `A` and a linear functional on `R`. -/
noncomputable def acR (ρ : Comodule k A V) (c : R →ₗ[k] k) : WithConv (A →ₗ[k] R) →ₗ[k] Module.End k V where
  toFun g := ρ.ac (c ∘ₗ g.ofConv)
  map_add' f g := by
    rw [ac, ac, ac, WithConv.ofConv_add, LinearMap.comp_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' a f := by
    rw [ac, ac, WithConv.ofConv_smul, LinearMap.comp_smul, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      RingHom.id_apply]

theorem ac_smul (ρ : Comodule k A V) (a : k) (f : A →ₗ[k] k) : ρ.ac (a • f) = a • ρ.ac f := by
  rw [ac, ac, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]

theorem acR_sm (ρ : Comodule k A V) (c : R →ₗ[k] k) (f : A →ₗ[k] k) (r : R) : ρ.acR c (sm f r) = c r • ρ.ac f := by
  rw [← ac_smul]
  refine congrArg ρ.ac ?_
  ext a
  change c (f a • r) = c r • f a
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem acR_sum {ι : Type*} (ρ : Comodule k A V) (c : R →ₗ[k] k) (I : Finset ι) (f : ι → A →ₗ[k] k) (r : ι → R) :
    ρ.acR c (∑ i ∈ I, sm (f i) (r i)) = ∑ i ∈ I, c (r i) • ρ.ac (f i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => acR_sm _ _ _ _

theorem acR_sum₂ {ι ι' : Type*} (ρ : Comodule k A V) (c : R →ₗ[k] k) (I : Finset ι) (J : Finset ι') (f : ι → A →ₗ[k] k) (r : ι → R)
    (g : ι' → A →ₗ[k] k) (s : ι' → R) : ρ.acR c ((∑ i ∈ I, sm (f i) (r i)) * ∑ j ∈ J, sm (g j) (s j)) =
      ∑ i ∈ I, ∑ j ∈ J, c (r i * s j) • (ρ.ac (f i) * ρ.ac (g j)) := by
  simp only [Finset.sum_mul_sum, map_sum, sm_mul, acR_sm, ac_mul]

theorem acR_sum₃ {ι ι' ι'' : Type*} (ρ : Comodule k A V) (c : R →ₗ[k] k) (I : Finset ι) (J : Finset ι') (K : Finset ι'')
    (f : ι → A →ₗ[k] k) (r : ι → R) (g : ι' → A →ₗ[k] k) (s : ι' → R) (h : ι'' → A →ₗ[k] k) (t : ι'' → R) :
    ρ.acR c ((∑ i ∈ I, sm (f i) (r i)) * (∑ j ∈ J, sm (g j) (s j)) * ∑ l ∈ K, sm (h l) (t l)) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ l ∈ K, c (r i * s j * t l) • (ρ.ac (f i) * ρ.ac (g j) * ρ.ac (h l)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sm_mul, sm_mul, acR_sm, ac_mul, WithConv.toConv_ofConv, ← WithConv.toConv_ofConv (WithConv.toConv (f i) * WithConv.toConv (g j)), ac_mul]

/-- A subspace which is stable under the operators of `fᵢ` is stable under those of `∑ᵢ fᵢ(·) rᵢ`. -/
def StabR (ρ : Comodule k A V) (U : Submodule k V) (g : WithConv (A →ₗ[k] R)) : Prop :=
  ∃ (n : ℕ) (f : Fin n → A →ₗ[k] k) (r : Fin n → R), g = ∑ i, sm (f i) (r i) ∧ ∀ i, ∀ u ∈ U, ρ.ac (f i) u ∈ U

theorem StabR.mul {ρ : Comodule k A V} {U : Submodule k V} {g h : WithConv (A →ₗ[k] R)} (hg : ρ.StabR U g) (hh : ρ.StabR U h) :
    ρ.StabR U (g * h) := by
  obtain ⟨n, f, r, rfl, hf⟩ := hg
  obtain ⟨m, f', r', rfl, hf'⟩ := hh
  refine ⟨n * m, fun i => (WithConv.toConv (f (finProdFinEquiv.symm i).1) * WithConv.toConv (f' (finProdFinEquiv.symm i).2)).ofConv,
    fun i => r (finProdFinEquiv.symm i).1 * r' (finProdFinEquiv.symm i).2, ?_, fun i u hu => ?_⟩
  · rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, sm_mul]; rfl
  · rw [ac_mul]; exact hf _ _ (hf' _ _ hu)

theorem StabR.of_sum {ρ : Comodule k A V} {U : Submodule k V} (n : ℕ) (f : ℕ → A →ₗ[k] k) (r : ℕ → R)
    (h : ∀ i < n, ∀ u ∈ U, ρ.ac (f i) u ∈ U) : ρ.StabR U (∑ i ∈ Finset.range n, sm (f i) (r i)) :=
  ⟨n, fun i => f i, fun i => r i, Finset.sum_range _, fun i => h i i.2⟩

theorem StabR.acR_mem {ρ : Comodule k A V} {U : Submodule k V} {g : WithConv (A →ₗ[k] R)} (hg : ρ.StabR U g) (c : R →ₗ[k] k) {u : V}
    (hu : u ∈ U) : ρ.acR c g u ∈ U := by
  obtain ⟨n, f, r, rfl, hf⟩ := hg
  rw [acR_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i u hu)

/-- Subcomodules are stable under all functionals. -/
theorem Subcomodule.ac_mem {ρ : Comodule k A V} (U : Subcomodule ρ) (f : A →ₗ[k] k) {u : V} (hu : u ∈ U.toSubmodule) :
    ρ.ac f u ∈ U.toSubmodule := by
  obtain ⟨z, hz⟩ := U.coact_mem u hu
  rw [ac, LinearMap.comp_apply, LinearMap.comp_apply, ← hz]
  clear hz
  induction z with
  | add x y hx hy => simp only [map_add]; exact add_mem hx hy
  | tmul w a => simpa using Submodule.smul_mem _ _ w.2

/-- The matrix coefficient `a = (φ ⊗ id)(ρ v)`. -/
noncomputable def coeffL (ρ : Comodule k A V) (φ : Module.Dual k V) : V →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ ρ.coact

theorem apply_coeffL (ρ : Comodule k A V) (φ : Module.Dual k V) (f : A →ₗ[k] k) (v : V) : f (ρ.coeffL φ v) = φ (ρ.ac f v) := by
  rw [ac, coeffL]
  simp only [LinearMap.comp_apply]
  generalize ρ.coact v = z
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w a => simp [mul_comm]

/-- A subspace `U` is a subcomodule if all matrix coefficients `(φ ⊗ id)(ρ u)` with `φ(U) = 0` vanish. -/
theorem coact_mem_of_coeffL (ρ : Comodule k A V) {U : Submodule k V} {u : V} (h : ∀ φ : Module.Dual k V, (∀ w ∈ U, φ w = 0) → ρ.coeffL φ u = 0) :
    ρ.coact u ∈ LinearMap.range (U.subtype.rTensor A) := by
  have hex : LinearMap.ker (U.mkQ.rTensor A) = LinearMap.range (U.subtype.rTensor A) :=
    LinearMap.exact_iff.1 (rTensor_exact A (LinearMap.exact_subtype_mkQ U) U.mkQ_surjective)
  rw [← hex, LinearMap.mem_ker]
  classical
  let b := Module.Basis.ofVectorSpace k (V ⧸ U)
  let e := (TensorProduct.congr b.repr (LinearEquiv.refl k A)).trans (TensorProduct.finsuppScalarLeft k A _)
  refine e.injective ?_
  rw [map_zero]
  ext i
  have h1 := h (b.coord i ∘ₗ U.mkQ) fun w hw => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hw, map_zero]
  rw [zero_apply, ← h1, coeffL]
  simp only [LinearMap.comp_apply]
  generalize ρ.coact u = z
  induction z with
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | tmul w a => simp [e, TensorProduct.finsuppScalarLeft_apply_tmul_apply]

end Comodule

/-! ### Coordinate functionals on `k[X] ⧸ (g)` -/

section AdjoinRoot

open Polynomial

variable {k : Type*} [Field k] {g : k[X]} (hg : g.Monic)

/-- The coefficient of `X ^ n` in the reduced representative. -/
noncomputable def cf (n : ℕ) : AdjoinRoot g →ₗ[k] k := Polynomial.lcoeff k n ∘ₗ AdjoinRoot.modByMonicHom hg

theorem cf_mk (n : ℕ) (f : k[X]) : cf hg n (AdjoinRoot.mk g f) = (f %ₘ g).coeff n := rfl

theorem eq_sum_cf (h1 : g ≠ 1) (r : AdjoinRoot g) : r = ∑ n ∈ Finset.range g.natDegree, cf hg n r • AdjoinRoot.root g ^ n := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  have h := AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g f)
  rw [AdjoinRoot.modByMonicHom_mk, Polynomial.as_sum_range_C_mul_X_pow' (f %ₘ g) (natDegree_modByMonic_lt f hg h1), map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, cf_mk, Algebra.smul_def]
  rfl

theorem cf_eq_zero (h1 : g ≠ 1) {n : ℕ} (hn : g.natDegree ≤ n) : cf hg n = 0 := by
  ext r
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  rw [cf_mk]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt f hg h1).trans_le hn)

theorem cf_root_pow (n : ℕ) {m : ℕ} (hm : m < g.natDegree) : cf hg n (AdjoinRoot.root g ^ m) = if n = m then 1 else 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, cf_mk, (modByMonic_eq_self_iff hg).2 ?_, coeff_X_pow]
  rw [degree_X_pow, degree_eq_natDegree hg.ne_zero]; exact_mod_cast hm

end AdjoinRoot

end GroupScheme

end AlgebraicGeometry

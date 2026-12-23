/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.SL2

/-!
# Gluing comorphisms into `SL₂` from the two big-cell charts

Let `S = SLHopf R (Fin 2)` (`R` a domain) and `CellRing R = R[t, a, b][t⁻¹]`, the coordinate ring
of the big cell `(t, a, b) ↦ y(b) diag(t, t⁻¹) x(a)` (`SL2.cellMap`). The two charts
`D(x₀₀) = Ω` and `D(x₁₀) = w⁻¹ Ω` (`w = [[0, 1], [-1, 0]]`) cover `SL₂`; on the second chart the
parametrisation is `(t, a, b) ↦ w⁻¹ y(b) diag(t, t⁻¹) x(a)`, with comorphism
`cellMap ∘ leftMulW.symm`. On the overlap `b ≠ 0`, the chart-1 point `(t, a, b)` has chart-2
coordinates `(bt, a + 1/(bt²), -1/b)`.

We write `OvRing R = R[t, a, b][(tb)⁻¹]` for the coordinate ring of the overlap in chart-1
coordinates, `ovFst, ovSnd : CellRing R → OvRing R` for the two chart inclusions, and
`ovFrac : OvRing R → Frac S` for the inclusion of the overlap into the function field.

## Main results

* `SL2.ovFst`, `SL2.ovSnd`: the overlap maps; `SL2.chartFrac₁ = ovFrac ∘ ovFst` and
  `SL2.chartFrac₂ = ovFrac ∘ ovSnd` satisfy `chartFrac₁ ∘ cellMap = (S → Frac S)`
  (`SL2.chartFrac₁_comp_cellMap`) and `chartFrac₂ ∘ cellMap ∘ leftMulW.symm = (S → Frac S)`
  (`SL2.chartFrac₂_comp_cellMap_leftMulW_symm`), and both are injective.
* `SL2.glue`, `SL2.cellMap_comp_glue`, `SL2.cellMap_leftMulW_symm_comp_glue` (**gluing**): two
  algebra maps `F, G : B → CellRing R` with `ovFst ∘ F = ovSnd ∘ G` (agreement on the overlap)
  come from a unique `φ : B → S` with `cellMap ∘ φ = F` and `cellMap ∘ leftMulW.symm ∘ φ = G`.
* `SL2.cellEval`, `SL2.cellEval_comp_cellMap`, `SL2.cellEval_comp_cellMap_leftMulW_symm`: over a
  field, a `k`-point `g` of `SL₂` with `g₀₀ ≠ 0` (resp. `g₁₀ ≠ 0`) factors through the first
  (resp. second) chart, with explicit coordinates.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace SL2

open MvPolynomial

/-! ### The overlap ring -/

section Overlap

variable (R : Type u) [CommRing R]

/-- `R[t, a, b][(tb)⁻¹]`: the overlap of the two charts, in chart-1 coordinates. -/
abbrev OvRing := Localization.Away (X 0 * X 2 : MvPolynomial (Fin 3) R)

/-- The coordinate `t` on the overlap. -/
noncomputable def ovT : OvRing R := algebraMap (MvPolynomial (Fin 3) R) (OvRing R) (X 0)
/-- The coordinate `a` on the overlap. -/
noncomputable def ovA : OvRing R := algebraMap (MvPolynomial (Fin 3) R) (OvRing R) (X 1)
/-- The coordinate `b` on the overlap. -/
noncomputable def ovB : OvRing R := algebraMap (MvPolynomial (Fin 3) R) (OvRing R) (X 2)
/-- `(tb)⁻¹` on the overlap. -/
noncomputable def ovInv : OvRing R :=
  IsLocalization.Away.invSelf (X 0 * X 2 : MvPolynomial (Fin 3) R)

lemma ovT_mul_ovB_mul_ovInv : ovT R * ovB R * ovInv R = 1 := by
  rw [ovT, ovB, ← map_mul]; exact IsLocalization.Away.mul_invSelf _

/-- Chart 1 on the overlap: `(t, a, b) ↦ (t, a, b)`. -/
noncomputable def ovFst : CellRing R →ₐ[R] OvRing R :=
  IsLocalization.Away.liftAlgHom (X 0 : MvPolynomial (Fin 3) R)
    (f := aeval ![ovT R, ovA R, ovB R])
    (by
      simp only [aeval_X, Matrix.cons_val_zero]
      exact IsUnit.of_mul_eq_one (ovB R * ovInv R) (by
        rw [← mul_assoc]; exact ovT_mul_ovB_mul_ovInv R))

/-- Chart 2 on the overlap: `(t, a, b) ↦ (bt, a + 1/(bt²), -1/b)`. -/
noncomputable def ovSnd : CellRing R →ₐ[R] OvRing R :=
  IsLocalization.Away.liftAlgHom (X 0 : MvPolynomial (Fin 3) R)
    (f := aeval ![ovB R * ovT R, ovA R + ovB R * ovInv R ^ 2, -(ovT R * ovInv R)])
    (by
      simp only [aeval_X, Matrix.cons_val_zero]
      exact IsUnit.of_mul_eq_one (ovInv R) (by
        rw [mul_comm (ovB R)]; exact ovT_mul_ovB_mul_ovInv R))

@[simp] lemma ovFst_cellT : ovFst R (cellT R) = ovT R := by simp [ovFst, cellT]
@[simp] lemma ovFst_cellA : ovFst R (cellA R) = ovA R := by simp [ovFst, cellA]
@[simp] lemma ovFst_cellB : ovFst R (cellB R) = ovB R := by simp [ovFst, cellB]
@[simp] lemma ovFst_cellTInv : ovFst R (cellTInv R) = ovB R * ovInv R := by
  have h : ovFst R (cellT R) * ovFst R (cellTInv R) = 1 := by
    rw [← map_mul, cellT_mul_cellTInv, map_one]
  rw [ovFst_cellT] at h
  linear_combination ovB R * ovInv R * h - ovFst R (cellTInv R) * ovT_mul_ovB_mul_ovInv R

@[simp] lemma ovSnd_cellT : ovSnd R (cellT R) = ovB R * ovT R := by simp [ovSnd, cellT]
@[simp] lemma ovSnd_cellA : ovSnd R (cellA R) = ovA R + ovB R * ovInv R ^ 2 := by
  simp [ovSnd, cellA]
@[simp] lemma ovSnd_cellB : ovSnd R (cellB R) = -(ovT R * ovInv R) := by simp [ovSnd, cellB]
@[simp] lemma ovSnd_cellTInv : ovSnd R (cellTInv R) = ovInv R := by
  have h : ovSnd R (cellT R) * ovSnd R (cellTInv R) = 1 := by
    rw [← map_mul, cellT_mul_cellTInv, map_one]
  rw [ovSnd_cellT] at h
  linear_combination ovInv R * h - ovSnd R (cellTInv R) * ovT_mul_ovB_mul_ovInv R

end Overlap

/-! ### The function field -/

section Frac

variable (R : Type u) [CommRing R] [IsDomain R]

/-- The function field `Frac S` of `SL₂`. -/
abbrev FracSL2 := FractionRing (SLHopf R (Fin 2))

/-- The coordinate `x_{ij}` in `Frac S`. -/
noncomputable def fracX (i j : Fin 2) : FracSL2 R :=
  algebraMap (SLHopf R (Fin 2)) (FracSL2 R) (coord R i j)

omit [IsDomain R] in
lemma fracX_det : fracX R 0 0 * fracX R 1 1 - fracX R 0 1 * fracX R 1 0 = 1 := by
  simp only [fracX, ← map_mul, ← map_sub, coord_det, map_one]

lemma coord_one_zero_ne_zero : coord R 1 0 ≠ 0 := by
  rw [← leftMulW_coord_zero_zero]
  exact (map_ne_zero_iff _ (leftMulW R).injective).mpr (coord_ne_zero R)

lemma fracX_zero_zero_ne_zero : fracX R 0 0 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (coord_ne_zero R)

lemma fracX_one_zero_ne_zero : fracX R 1 0 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (coord_one_zero_ne_zero R)

/-- The overlap inside the function field: `t ↦ x₀₀, a ↦ x₀₁/x₀₀, b ↦ x₁₀/x₀₀`. -/
noncomputable def ovFrac : OvRing R →ₐ[R] FracSL2 R :=
  IsLocalization.Away.liftAlgHom (X 0 * X 2 : MvPolynomial (Fin 3) R)
    (f := aeval ![fracX R 0 0, fracX R 0 1 * (fracX R 0 0)⁻¹, fracX R 1 0 * (fracX R 0 0)⁻¹])
    (by
      simp only [map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      apply Ne.isUnit
      have := fracX_zero_zero_ne_zero R
      have := fracX_one_zero_ne_zero R
      field_simp
      exact fracX_one_zero_ne_zero R)

@[simp] lemma ovFrac_ovT : ovFrac R (ovT R) = fracX R 0 0 := by simp [ovFrac, ovT]
@[simp] lemma ovFrac_ovA : ovFrac R (ovA R) = fracX R 0 1 * (fracX R 0 0)⁻¹ := by
  simp [ovFrac, ovA]
@[simp] lemma ovFrac_ovB : ovFrac R (ovB R) = fracX R 1 0 * (fracX R 0 0)⁻¹ := by
  simp [ovFrac, ovB]
@[simp] lemma ovFrac_ovInv : ovFrac R (ovInv R) = (fracX R 1 0)⁻¹ := by
  have h := congrArg (ovFrac R) (ovT_mul_ovB_mul_ovInv R)
  rw [map_mul, map_mul, map_one, ovFrac_ovT, ovFrac_ovB] at h
  have h0 := fracX_zero_zero_ne_zero R
  have h1 := fracX_one_zero_ne_zero R
  field_simp at h
  field_simp
  linear_combination h

/-- Chart 1 into the function field. -/
noncomputable def chartFrac₁ : CellRing R →ₐ[R] FracSL2 R := (ovFrac R).comp (ovFst R)

/-- Chart 2 into the function field. -/
noncomputable def chartFrac₂ : CellRing R →ₐ[R] FracSL2 R := (ovFrac R).comp (ovSnd R)

/-- `chartFrac₁ ∘ cellMap` is the inclusion `S → Frac S`. -/
theorem chartFrac₁_comp_cellMap :
    (chartFrac₁ R).comp (cellMap R) = IsScalarTower.toAlgHom R (SLHopf R (Fin 2)) (FracSL2 R) := by
  have h0 := fracX_zero_zero_ne_zero R
  have hd := fracX_det R
  apply algHom_ext
  intro i j
  show _ = fracX R i j
  simp only [AlgHom.comp_apply, chartFrac₁]
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, cellMap_coord_zero_one, map_mul, ovFst_cellT,
      ovFst_cellA, ovFrac_ovT, ovFrac_ovA]
    field_simp
  · simp only [Fin.zero_eta, Fin.mk_one, cellMap_coord_one_zero, map_mul, ovFst_cellT,
      ovFst_cellB, ovFrac_ovT, ovFrac_ovB]
    field_simp
  · simp only [Fin.mk_one, cellMap_coord_one_one, map_add, map_mul, ovFst_cellT, ovFst_cellA,
      ovFst_cellB, ovFst_cellTInv, ovFrac_ovT, ovFrac_ovA, ovFrac_ovB, ovFrac_ovInv]
    have h1 := fracX_one_zero_ne_zero R
    field_simp
    linear_combination -hd

/-- `chartFrac₂ ∘ cellMap ∘ leftMulW.symm` is the inclusion `S → Frac S`. -/
theorem chartFrac₂_comp_cellMap_leftMulW_symm :
    ((chartFrac₂ R).comp (cellMap R)).comp (leftMulW R).symm.toAlgHom =
      IsScalarTower.toAlgHom R (SLHopf R (Fin 2)) (FracSL2 R) := by
  have h0 := fracX_zero_zero_ne_zero R
  have h1 := fracX_one_zero_ne_zero R
  have hd := fracX_det R
  apply algHom_ext
  intro i j
  show _ = fracX R i j
  simp only [AlgHom.comp_apply, chartFrac₂, AlgEquiv.toAlgHom_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, leftMulW_symm_coord_zero_zero, map_neg, cellMap_coord_one_zero,
      map_mul, ovSnd_cellB, ovSnd_cellT, ovFrac_ovT, ovFrac_ovB, ovFrac_ovInv]
    field_simp
  · simp only [Fin.zero_eta, Fin.mk_one, leftMulW_symm_coord_zero_one, map_neg,
      cellMap_coord_one_one, map_add, map_mul, ovSnd_cellB, ovSnd_cellT, ovSnd_cellA,
      ovSnd_cellTInv, map_pow, ovFrac_ovT, ovFrac_ovA, ovFrac_ovB, ovFrac_ovInv]
    field_simp
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, leftMulW_symm_coord_one_zero, cellMap_coord_zero_zero,
      ovSnd_cellT, map_mul, ovFrac_ovT, ovFrac_ovB]
    field_simp
  · simp only [Fin.mk_one, leftMulW_symm_coord_one_one, cellMap_coord_zero_one, map_mul,
      map_add, map_pow, ovSnd_cellT, ovSnd_cellA, ovFrac_ovT, ovFrac_ovA, ovFrac_ovB, ovFrac_ovInv]
    field_simp
    linear_combination -hd

lemma chartFrac₁_cellMap (s : SLHopf R (Fin 2)) :
    chartFrac₁ R (cellMap R s) = algebraMap _ (FracSL2 R) s :=
  DFunLike.congr_fun (chartFrac₁_comp_cellMap R) s

lemma chartFrac₂_cellMap (s : SLHopf R (Fin 2)) :
    chartFrac₂ R (cellMap R s) = algebraMap _ (FracSL2 R) (leftMulW R s) := by
  have h := DFunLike.congr_fun (chartFrac₂_comp_cellMap_leftMulW_symm R) (leftMulW R s)
  simpa using h

lemma chartFrac₁_cellT : chartFrac₁ R (cellT R) = fracX R 0 0 := by
  rw [← cellMap_coord_zero_zero, chartFrac₁_cellMap]; rfl

lemma chartFrac₂_cellT : chartFrac₂ R (cellT R) = fracX R 1 0 := by
  rw [← cellMap_coord_zero_zero, chartFrac₂_cellMap, leftMulW_coord_zero_zero]; rfl

omit [IsDomain R] in
/-- Every element of `R[t, a, b][t⁻¹]` becomes a value of `cellMap` after multiplying by a power
of `t`. -/
lemma exists_cellT_pow_mul_eq_cellMap (z : CellRing R) :
    ∃ (n : ℕ) (s : SLHopf R (Fin 2)), cellT R ^ n * z = cellMap R s := by
  obtain ⟨y, rfl⟩ := (bigCellEquiv R).surjective z
  obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, hs⟩ :=
    IsLocalization.surj (Submonoid.powers (coord R 0 0)) y
  refine ⟨n, s, ?_⟩
  have h := congrArg (bigCellEquiv R) hs
  simp only [map_mul, bigCellEquiv_algebraMap, map_pow, cellMap_coord_zero_zero] at h
  rw [mul_comm, h]

theorem chartFrac₁_injective : Function.Injective (chartFrac₁ R) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, s, hs⟩ := exists_cellT_pow_mul_eq_cellMap R z
  have h := congrArg (chartFrac₁ R) hs
  rw [map_mul, hz, mul_zero, chartFrac₁_cellMap, eq_comm,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  rw [h, map_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (cellT_ne_zero R))

theorem chartFrac₂_injective : Function.Injective (chartFrac₂ R) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, s, hs⟩ := exists_cellT_pow_mul_eq_cellMap R z
  have h := congrArg (chartFrac₂ R) hs
  rw [map_mul, hz, mul_zero, chartFrac₂_cellMap, eq_comm,
    map_eq_zero_iff _ (IsFractionRing.injective _ _),
    map_eq_zero_iff _ (leftMulW R).injective] at h
  rw [h, map_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (cellT_ne_zero R))

end Frac

/-! ### Gluing -/

section Glue

variable (R : Type u) [CommRing R] [IsDomain R] {B : Type*} [CommRing B] [Algebra R B]

variable {R} in
lemma glue_mem_range (F G : B →ₐ[R] CellRing R) (h : (ovFst R).comp F = (ovSnd R).comp G)
    (x : B) :
    (chartFrac₁ R).comp F x ∈
      (IsScalarTower.toAlgHom R (SLHopf R (Fin 2)) (FracSL2 R)).range := by
  have hFG : chartFrac₁ R (F x) = chartFrac₂ R (G x) := by
    simp only [chartFrac₁, chartFrac₂, AlgHom.comp_apply]
    rw [← AlgHom.comp_apply (ovFst R), h, AlgHom.comp_apply]
  obtain ⟨n, s, hs⟩ := exists_cellT_pow_mul_eq_cellMap R (F x)
  obtain ⟨m, s', hs'⟩ := exists_cellT_pow_mul_eq_cellMap R (G x)
  obtain ⟨y, hy⟩ := exists_eq_algebraMap_of_mul_pow_mem R (chartFrac₁ R (F x)) (n := n) (m := m)
    ⟨s, by
      have := congrArg (chartFrac₁ R) hs
      rwa [map_mul, map_pow, chartFrac₁_cellT, chartFrac₁_cellMap] at this⟩
    ⟨leftMulW R s', by
      have := congrArg (chartFrac₂ R) hs'
      rwa [map_mul, map_pow, chartFrac₂_cellT, chartFrac₂_cellMap, ← hFG] at this⟩
  exact ⟨y, by simp [hy]⟩

/-- **Gluing.** Two algebra maps `F, G : B → R[t, a, b][t⁻¹]` that agree on the overlap glue to
an algebra map `B → S` (the comorphism of a morphism `SL₂ → Spec B` given on the two charts). -/
noncomputable def glue (F G : B →ₐ[R] CellRing R) (h : (ovFst R).comp F = (ovSnd R).comp G) :
    B →ₐ[R] SLHopf R (Fin 2) :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom R (SLHopf R (Fin 2)) (FracSL2 R))
      (IsFractionRing.injective _ _)).symm.toAlgHom.comp
    (((chartFrac₁ R).comp F).codRestrict _ (glue_mem_range F G h))

lemma algebraMap_glue (F G : B →ₐ[R] CellRing R) (h : (ovFst R).comp F = (ovSnd R).comp G)
    (x : B) : algebraMap _ (FracSL2 R) (glue R F G h x) = chartFrac₁ R (F x) := by
  have h1 : AlgEquiv.ofInjective (IsScalarTower.toAlgHom R (SLHopf R (Fin 2)) (FracSL2 R))
      (IsFractionRing.injective _ _) (glue R F G h x) =
      ((chartFrac₁ R).comp F).codRestrict _ (glue_mem_range F G h) x := by
    rw [glue, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply]
  calc algebraMap _ (FracSL2 R) (glue R F G h x)
      = IsScalarTower.toAlgHom R (SLHopf R (Fin 2)) (FracSL2 R) (glue R F G h x) := rfl
    _ = ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom R (SLHopf R (Fin 2)) (FracSL2 R))
          (IsFractionRing.injective _ _) (glue R F G h x) : _) : FracSL2 R) :=
        (AlgEquiv.ofInjective_apply _ _ _).symm
    _ = _ := congrArg Subtype.val h1
    _ = chartFrac₁ R (F x) := AlgHom.coe_codRestrict _ _ _ x

/-- The glued map restricts to `F` on the first chart. -/
theorem cellMap_comp_glue (F G : B →ₐ[R] CellRing R) (h : (ovFst R).comp F = (ovSnd R).comp G) :
    (cellMap R).comp (glue R F G h) = F := by
  ext x
  apply chartFrac₁_injective R
  rw [AlgHom.comp_apply, chartFrac₁_cellMap, algebraMap_glue]

/-- The glued map restricts to `G` on the second chart. -/
theorem cellMap_leftMulW_symm_comp_glue (F G : B →ₐ[R] CellRing R)
    (h : (ovFst R).comp F = (ovSnd R).comp G) :
    ((cellMap R).comp (leftMulW R).symm.toAlgHom).comp (glue R F G h) = G := by
  ext x
  apply chartFrac₂_injective R
  have e := DFunLike.congr_fun (chartFrac₂_comp_cellMap_leftMulW_symm R) (glue R F G h x)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    IsScalarTower.coe_toAlgHom'] at e ⊢
  rw [e, algebraMap_glue]
  simp only [chartFrac₁, chartFrac₂, AlgHom.comp_apply]
  rw [← AlgHom.comp_apply (ovFst R), h, AlgHom.comp_apply]

end Glue

/-! ### `k`-points on the two charts -/

section Points

variable {k : Type u} [Field k]

/-- The `k`-point `(t, a, b)` of the big cell, as an algebra map `R[t, a, b][t⁻¹] → k`. -/
noncomputable def cellEval (t : kˣ) (a b : k) : CellRing k →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (X 0 : MvPolynomial (Fin 3) k) (f := aeval ![(t : k), a, b])
    (by simp)

@[simp] lemma cellEval_cellT (t : kˣ) (a b : k) : cellEval t a b (cellT k) = t := by
  simp [cellEval, cellT]
@[simp] lemma cellEval_cellA (t : kˣ) (a b : k) : cellEval t a b (cellA k) = a := by
  simp [cellEval, cellA]
@[simp] lemma cellEval_cellB (t : kˣ) (a b : k) : cellEval t a b (cellB k) = b := by
  simp [cellEval, cellB]
@[simp] lemma cellEval_cellTInv (t : kˣ) (a b : k) :
    cellEval t a b (cellTInv k) = (t : k)⁻¹ := by
  have h : cellEval t a b (cellT k) * cellEval t a b (cellTInv k) = 1 := by
    rw [← map_mul, cellT_mul_cellTInv, map_one]
  rw [cellEval_cellT] at h
  exact eq_inv_of_mul_eq_one_right h

/-- A `k`-point `g` of `SL₂` with `g₀₀ ≠ 0` is `y(b) diag(t, t⁻¹) x(a)` with `t = g₀₀`,
`a = g₀₁/g₀₀`, `b = g₁₀/g₀₀`. -/
theorem cellEval_comp_cellMap (g : SLHopf k (Fin 2) →ₐ[k] k) (hg : g (coord k 0 0) ≠ 0) :
    (cellEval (Units.mk0 _ hg) (g (coord k 0 1) / g (coord k 0 0))
      (g (coord k 1 0) / g (coord k 0 0))).comp (cellMap k) = g := by
  have hd := congrArg g (coord_det k)
  simp only [map_sub, map_mul, map_one] at hd
  apply algHom_ext
  intro i j
  rw [AlgHom.comp_apply]
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, cellMap_coord_zero_one, map_mul, cellEval_cellT,
      cellEval_cellA, Units.val_mk0]
    field_simp
  · simp only [Fin.zero_eta, Fin.mk_one, cellMap_coord_one_zero, map_mul, cellEval_cellT,
      cellEval_cellB, Units.val_mk0]
    field_simp
  · simp only [Fin.mk_one, cellMap_coord_one_one, map_add, map_mul, cellEval_cellT,
      cellEval_cellA, cellEval_cellB, cellEval_cellTInv, Units.val_mk0]
    field_simp
    linear_combination -hd

/-- A `k`-point `g` of `SL₂` with `g₁₀ ≠ 0` is `w⁻¹ y(b) diag(t, t⁻¹) x(a)` with `t = g₁₀`,
`a = g₁₁/g₁₀`, `b = -g₀₀/g₁₀`. -/
theorem cellEval_comp_cellMap_leftMulW_symm (g : SLHopf k (Fin 2) →ₐ[k] k)
    (hg : g (coord k 1 0) ≠ 0) :
    ((cellEval (Units.mk0 _ hg) (g (coord k 1 1) / g (coord k 1 0))
      (-(g (coord k 0 0) / g (coord k 1 0)))).comp (cellMap k)).comp
        (leftMulW k).symm.toAlgHom = g := by
  have hd := congrArg g (coord_det k)
  simp only [map_sub, map_mul, map_one] at hd
  apply algHom_ext
  intro i j
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, leftMulW_symm_coord_zero_zero, map_neg, cellMap_coord_one_zero,
      map_mul, cellEval_cellT, cellEval_cellB, Units.val_mk0]
    field_simp
  · simp only [Fin.zero_eta, Fin.mk_one, leftMulW_symm_coord_zero_one, map_neg,
      cellMap_coord_one_one, map_add, map_mul, cellEval_cellT, cellEval_cellA, cellEval_cellB,
      cellEval_cellTInv, Units.val_mk0]
    field_simp
    linear_combination hd
  · simp
  · simp only [Fin.mk_one, leftMulW_symm_coord_one_one, cellMap_coord_zero_one, map_mul,
      cellEval_cellT, cellEval_cellA, Units.val_mk0]
    field_simp

end Points

end SL2

end GroupScheme

end AlgebraicGeometry

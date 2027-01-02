/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.WeightTorus
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-!
# Dynamic parabolics, Levis and unipotent radicals of matrix groups: block form

For weights `ν : n → ℤ` the diagonal cocharacter `t ↦ diag(t^{ν_i})` of `GL_n` has
`P(ν)(k) = {g : g_ij = 0 whenever ν_i < ν_j}`, `L(ν)(k) = {g : g_ij = 0 whenever ν_i ≠ ν_j}` and
`U(ν)(k)` the elements of `P(ν)(k)` whose diagonal blocks are the identity.

* `killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff` (and Levi and unipotent versions): the
  statements for `GL_n`, in terms of the entries `x (X_ij)` of a `k`-point `x`.
* `cocharFactorsThrough_cocharOfWeights_wt`: if `ν_i = ⟨y, w_i⟩` for a cocharacter `y` of the
  torus `wtTorusIdeal w`, and `J ≤ wtTorusIdeal w`, the cocharacter `diag(t^{ν_i})` of `GL_n`
  factors through the closed subgroup `GL_n/J`.
* `killsIdeal_dynamicParabolicIdeal_wt_iff` (and Levi and unipotent versions): for a `k`-point `x`
  of `G = GL_n/J`, `x ∈ P_G(λ)(k)` iff the entries `x(X_ij)` vanish whenever `ν_i < ν_j`, etc.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section GLBlocks

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- The entries of the conjugation orbit of a `k`-point `x` of `GL_n` under `diag(t^{ν_i})`. -/
lemma orbitHom_cocharOfWeights_glX (ν : n → ℤ) (x : WithConv (GLHopf k n →ₐ[k] k)) (i j : n) :
    ((orbitHom k k (GL.cocharOfWeights k ν) x).ofConv (glX k n i j)) =
      AddMonoidAlgebra.single (ν i - ν j) (x.ofConv (glX k n i j)) := by
  have h := GL.conjOrbit_cocharOfWeights_entry k ν ((GLHopf.pointsEquiv k k n) x) i j
  have hx : GL.ofMatrix k ((GLHopf.pointsEquiv k k n) x) = Spec.mapMulEquiv x := by
    simp [GL.ofMatrix]
  rw [hx, conjOrbitHom_specMap] at h
  rw [MulEquiv.symm_apply_apply] at h
  exact h

/-- `P_{GL_n}(ν)(k)`: a `k`-point `x` of `GL_n` kills the ideal of the dynamic parabolic of
`diag(t^{ν_i})` iff `x(X_ij) = 0` whenever `ν_i < ν_j`. -/
theorem killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff (ν : n → ℤ)
    (x : WithConv (GLHopf k n →ₐ[k] k)) :
    KillsIdeal k (GLHopf k n) (dynamicParabolicIdeal k (GLHopf k n) (GL.cocharOfWeights k ν)) x ↔
      ∀ i j : n, ν i < ν j → x.ofConv (glX k n i j) = 0 := by
  rw [killsIdeal_parabolic_iff, ← mem_dynamicParabolic_mapMulEquiv_iff]
  have hx : GL.ofMatrix k ((GLHopf.pointsEquiv k k n) x) = Spec.mapMulEquiv x := by
    simp [GL.ofMatrix]
  rw [← hx, GL.mem_dynamicParabolic_cocharOfWeights_iff]
  rfl

/-- `L_{GL_n}(ν)(k)`: `x(X_ij) = 0` whenever `ν_i ≠ ν_j` (block diagonal matrices). -/
theorem killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff (ν : n → ℤ)
    (x : WithConv (GLHopf k n →ₐ[k] k)) :
    KillsIdeal k (GLHopf k n) (dynamicLeviIdeal k (GLHopf k n) (GL.cocharOfWeights k ν)) x ↔
      ∀ i j : n, ν i ≠ ν j → x.ofConv (glX k n i j) = 0 := by
  rw [killsIdeal_levi_iff, ← mem_dynamicLevi_mapMulEquiv_iff]
  have hx : GL.ofMatrix k ((GLHopf.pointsEquiv k k n) x) = Spec.mapMulEquiv x := by
    simp [GL.ofMatrix]
  rw [← hx, GL.mem_dynamicLevi_cocharOfWeights_iff]
  rfl

/-- `U_{GL_n}(ν)(k)`: block unitriangular matrices, i.e. `x(X_ij) = 0` whenever `ν_i < ν_j` and
`x(X_ij) = δ_ij` whenever `ν_i = ν_j`. -/
theorem killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff (ν : n → ℤ)
    (x : WithConv (GLHopf k n →ₐ[k] k)) :
    KillsIdeal k (GLHopf k n) (dynamicUnipotentIdeal k (GLHopf k n) (GL.cocharOfWeights k ν)) x ↔
      (∀ i j : n, ν i < ν j → x.ofConv (glX k n i j) = 0) ∧
        ∀ i j : n, ν i = ν j → x.ofConv (glX k n i j) = if i = j then 1 else 0 := by
  set c := GL.cocharOfWeights k ν with hc
  have hcounit : ∀ i j : n, Coalgebra.counit (R := k) (glX k n i j) = if i = j then 1 else 0 :=
    fun i j => glCounit_glX k n i j
  have hc0 : ∀ i j : n, x.ofConv (dynCoeff k c 0 (glX k n i j)) =
      if ν i = ν j then x.ofConv (glX k n i j) else 0 := by
    intro i j
    rw [← orbitHom_coeff, hc, orbitHom_cocharOfWeights_glX]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : ν i = ν j
    · simp [h]
    · have h' : ¬ ((0 : ℤ) = ν i - ν j) := by omega
      simp [h, h']
  have hP : (∀ a : GLHopf k n, ∀ m : ℤ, m < 0 → x.ofConv (dynCoeff k c m a) = 0) ↔
      ∀ i j : n, ν i < ν j → x.ofConv (glX k n i j) = 0 := by
    rw [← mem_parSubgroup_iff, ← killsIdeal_parabolic_iff,
      killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff]
  rw [killsIdeal_unipotent_iff, mem_uniSubgroup_iff, hP]
  constructor
  · rintro ⟨hpar, hzero⟩
    refine ⟨hpar, fun i j hij => ?_⟩
    have h := hzero (glX k n i j)
    rw [hc0, hcounit] at h
    simpa [hij, Algebra.algebraMap_self] using h
  · rintro ⟨hpar, hunit⟩
    refine ⟨hpar, fun a => ?_⟩
    have hmem : x ∈ parSubgroup k k c := by
      rw [← killsIdeal_parabolic_iff, hc, killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff]
      exact hpar
    obtain ⟨ψ, hψ⟩ := hmem
    have h1 : ∀ b : GLHopf k n, x.ofConv (dynCoeff k c 0 b) = evalZeroT k k (ψ.ofConv b) := by
      intro b
      have := congrArg (fun φ => φ.ofConv b) hψ
      simp only [convPost_ofConv_apply] at this
      rw [← orbitHom_coeff, ← this, polyT_coeff_zero]
    have hℓ : (evalZeroT k k).comp ψ.ofConv = Bialgebra.counitAlgHom k (GLHopf k n) := by
      apply glHopf_algHom_ext
      intro i j
      rw [AlgHom.comp_apply, ← h1, hc0]
      change _ = Coalgebra.counit (R := k) (glX k n i j)
      rw [hcounit]
      by_cases hν : ν i = ν j
      · simp [hν, hunit i j hν]
      · have hij : i ≠ j := fun h => hν (h ▸ rfl)
        simp [hν, hij]
    rw [h1]
    have := congrArg (fun φ => φ a) hℓ
    simpa using this

end GLBlocks

section GroupBlocks

variable (k : Type u) [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

omit [IsAlgClosed k] in
lemma cocharAlg_cocharOfWeights (ν : n → ℤ) :
    cocharAlg k (GL.cocharOfWeights k ν) = (GLHopf.cocharBialgHom k ν).toAlgHom := by
  apply WithConv.toConv_injective
  apply (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := GmHopf k)).injective
  rw [mapMulEquiv_cocharAlg]
  rfl

/-- Pairing a cocharacter `y` of the torus with the weights `w`: the algebra map
`k[ℤ^r] → k[t, t⁻¹]`, `e_v ↦ t^{⟨y, v⟩}`. -/
noncomputable def wtEvalAlgHom (y : Fin r → ℤ) :
    AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] GmHopf k :=
  AddMonoidAlgebra.mapDomainAlgHom k k
    ({ toFun := fun v => ∑ l, y l * v.down l
       map_zero' := by simp
       map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib] } : DiagM.{u} r →+ ℤ)

omit [IsAlgClosed k] in
/-- If `ν_i = ⟨y, w_i⟩`, the cocharacter `diag(t^{ν_i})` of `GL_n` is `y` composed with the torus
`wtTorusIdeal w`: it kills `wtTorusIdeal w`. -/
lemma cocharBialgHom_eq_wtEval {w : n → (Fin r → ℤ)} (y : Fin r → ℤ) (ν : n → ℤ)
    (hν : ∀ i, ν i = ∑ l, y l * w i l) (a : GLHopf k n) :
    GLHopf.cocharBialgHom k ν a = wtEvalAlgHom.{u} k y (wtBialgHom.{u} k w a) := by
  have : (GLHopf.cocharBialgHom k ν).toAlgHom =
      (wtEvalAlgHom.{u} k y).comp (wtBialgHom.{u} k w).toAlgHom := by
    apply glHopf_algHom_ext
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [wtBialgHom, wtVec, wtEvalAlgHom, hν]
    · simp [wtBialgHom, hij]
  exact AlgHom.congr_fun this a

/-- If `ν_i = ⟨y, w_i⟩` and `J ≤ wtTorusIdeal w`, the cocharacter `diag(t^{ν_i})` of `GL_n`
factors through the closed subgroup `GL_n / J`. -/
lemma cocharFactorsThrough_cocharOfWeights_wt
    {k : Type u} [Field k] [IsAlgClosed k]
    {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
    {w : n → (Fin r → ℤ)} (y : Fin r → ℤ) (ν : n → ℤ)
    (hν : ∀ i, ν i = ∑ l, y l * w i l) (J : Ideal (GLHopf k n))
    (hJ : J ≤ wtTorusIdeal.{u} k w) :
    CocharFactorsThrough J (GL.cocharOfWeights k ν) := by
  intro a ha
  rw [cocharAlg_cocharOfWeights]
  change GLHopf.cocharBialgHom k ν a = 0
  rw [cocharBialgHom_eq_wtEval k y ν hν, (mem_wtTorusIdeal k w a).1 (hJ ha), map_zero]

variable {k} in
/-- The cocharacter `diag(t^{ν_i})`, `ν_i = ⟨y, w_i⟩`, as a cocharacter of `G = GL_n / J` for a
closed subgroup `G` containing the torus `wtTorusIdeal w`. -/
noncomputable def cocharOfWeightsWt {w : n → (Fin r → ℤ)} (y : Fin r → ℤ) (ν : n → ℤ)
    (hν : ∀ i, ν i = ∑ l, y l * w i l) (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hJ : J ≤ wtTorusIdeal.{u} k w) :
    Cocharacter k (Spec[k] (GLHopf k n ⧸ J)) :=
  cocharRestrict J (GL.cocharOfWeights k ν) (cocharFactorsThrough_cocharOfWeights_wt y ν hν J hJ)

section Final

variable {k} {w : n → (Fin r → ℤ)} (y : Fin r → ℤ) (ν : n → ℤ)
    (hν : ∀ i, ν i = ∑ l, y l * w i l) (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hJ : J ≤ wtTorusIdeal.{u} k w)
    (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k))

include hν hJ

/-- **`P_λ(G)(k)`** for `G = GL_n / J ⊇ T`: a `k`-point `x` of `G` lies in the dynamic parabolic
of `λ = diag(t^{ν_i})`, `ν = w·y`, iff `x(X_ij) = 0` whenever `ν_i < ν_j`. -/
theorem killsIdeal_dynamicParabolicIdeal_wt_iff :
    KillsIdeal k (GLHopf k n ⧸ J)
        (dynamicParabolicIdeal k (GLHopf k n ⧸ J) (cocharOfWeightsWt y ν hν J hJ)) x ↔
      ∀ i j : n, ν i < ν j → x.ofConv (Ideal.Quotient.mk J (glX k n i j)) = 0 := by
  rw [cocharOfWeightsWt, ← map_mk_dynamicParabolicIdeal J _
      (cocharFactorsThrough_cocharOfWeights_wt y ν hν J hJ),
    killsIdeal_map_mk_iff, killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff]
  rfl

/-- **`L_λ(G)(k)`**: `x(X_ij) = 0` whenever `ν_i ≠ ν_j` (block diagonal). -/
theorem killsIdeal_dynamicLeviIdeal_wt_iff :
    KillsIdeal k (GLHopf k n ⧸ J)
        (dynamicLeviIdeal k (GLHopf k n ⧸ J) (cocharOfWeightsWt y ν hν J hJ)) x ↔
      ∀ i j : n, ν i ≠ ν j → x.ofConv (Ideal.Quotient.mk J (glX k n i j)) = 0 := by
  rw [cocharOfWeightsWt, ← map_mk_dynamicLeviIdeal J _
      (cocharFactorsThrough_cocharOfWeights_wt y ν hν J hJ),
    killsIdeal_map_mk_iff, killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff]
  rfl

/-- **`U_λ(G)(k)`**: block unitriangular: `x(X_ij) = 0` whenever `ν_i < ν_j`, and `x(X_ij) = δ_ij`
whenever `ν_i = ν_j`. -/
theorem killsIdeal_dynamicUnipotentIdeal_wt_iff :
    KillsIdeal k (GLHopf k n ⧸ J)
        (dynamicUnipotentIdeal k (GLHopf k n ⧸ J) (cocharOfWeightsWt y ν hν J hJ)) x ↔
      (∀ i j : n, ν i < ν j → x.ofConv (Ideal.Quotient.mk J (glX k n i j)) = 0) ∧
        ∀ i j : n, ν i = ν j →
          x.ofConv (Ideal.Quotient.mk J (glX k n i j)) = if i = j then 1 else 0 := by
  rw [cocharOfWeightsWt, ← map_mk_dynamicUnipotentIdeal J _
      (cocharFactorsThrough_cocharOfWeights_wt y ν hν J hJ),
    killsIdeal_map_mk_iff, killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff]
  rfl

end Final

end GroupBlocks

end GroupScheme
end AlgebraicGeometry


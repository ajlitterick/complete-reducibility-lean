/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.ClassicalGroups
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Standard forms for the classical groups, and linear algebra of quadratic forms

The standard symplectic form `ωStd l` on `k^{l ⊕ l}` (Mathlib's `Matrix.J`), the standard
quadratic forms `qD l` on `k^{l ⊕ l}` (type `D`) and `qB l` on `k^{Option (l ⊕ l)}` (type `B`),
together with the linear algebra of nonsingular quadratic forms used for them.

## Indexing and weights

Basis vectors are `e_{inl i}` and `e_{inr i}` (the latter written `e_{i'}`), and `e_none` for the
extra vector of type `B`. The intended maximal torus is diagonal, and the intended weight map is
`w (inl i) = ε_i`, `w (inr i) = -ε_i`, `w none = 0` in `ℤ^l`, where `l = Fin n` and
`ε_i = ClassicalRoots.eps i`. This matches `AlgGroups.RootData.ClassicalRoots`, where `B_n`, `C_n`,
`D_n` are given by roots in `Fin n → ℤ` with standard basis `ε_i`. (`ClassicalRoots` itself does not
mention the index types `l ⊕ l`, so the only convention to fix is this weight map.)

* `ωStd l k v w = vᵀ J w`; `spGroupStdEquiv`: `spGroup k (l ⊕ l) (ωStd l k) ≃* Matrix.symplecticGroup l k`.
* `qD l k x = ∑ i, x_{i} x_{i'}`, `qB l k x = x_0² + qD`.
* `QuadraticMap.IsNonsingular`: the polar radical meets the zero set of `Q` only in `0`; equivalently
  Mathlib's `Q.radical = ⊥`. For `qD`, the polar form is nondegenerate; for `qB` the polar radical is
  `k e_0` when `char k = 2` and `0` otherwise.
* `QuadraticMap.IsTotallySingular`, and `finrank_mul_two_le_of_isTotallySingular`: in a nonsingular
  space a totally singular subspace has dimension at most half. In particular there is no totally
  singular `3`-space in dimension `≤ 5`.
* `qSum`: orthogonal sum of quadratic forms on `n₁ ⊕ n₂`, and `blockDiag` isometries.
-/

open Matrix Module

namespace QuadraticMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A quadratic form is *nonsingular* if its polar radical meets its zero set only in `0`:
every `v` with `Q v = 0` and `polar Q v = 0` is zero. This is Mathlib's `Q.radical = ⊥`, and in
characteristic `≠ 2` means the polar form is nondegenerate. In characteristic 2 it allows a
defect (a nonzero radical of the polar form), of dimension at most one if `k` is perfect and `V` is finite-dimensional. Over an
imperfect field the defect can be larger: `x² + t y²` over `𝔽₂(t)` is nonsingular in this sense, with polar form zero. -/
def IsNonsingular (Q : QuadraticForm k V) : Prop :=
  ∀ v : V, Q v = 0 → Q.polarBilin v = 0 → v = 0

lemma isNonsingular_iff_radical_eq_bot (Q : QuadraticForm k V) :
    Q.IsNonsingular ↔ Q.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h v hv; exact h v hv.1 hv.2
  · intro h v h1 h2; exact h v ⟨h1, h2⟩

/-- A subspace on which `Q` vanishes identically. -/
def IsTotallySingular (Q : QuadraticForm k V) (U : Submodule k V) : Prop :=
  ∀ u ∈ U, Q u = 0

lemma IsTotallySingular.polar_eq_zero {Q : QuadraticForm k V} {U : Submodule k V}
    (hU : Q.IsTotallySingular U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) : polar Q x y = 0 := by
  have := hU (x + y) (U.add_mem hx hy)
  have h2 := QuadraticMap.map_add Q x y
  rw [hU x hx, hU y hy] at *
  simp only [polar]
  rw [this, hU x hx, hU y hy]; ring

end QuadraticMap

namespace ClassicalForms

open QuadraticMap

section Symplectic

variable (l : Type) [Fintype l] [DecidableEq l] (k : Type*) [Field k]

/-- The standard symplectic form on `k^{l ⊕ l}`: `ω(v, w) = vᵀ J w` for Mathlib's `Matrix.J`. -/
def ωStd : LinearMap.BilinForm k ((l ⊕ l) → k) :=
  Matrix.toLinearMap₂' k (Matrix.J l k)

lemma ωStd_apply (v w : (l ⊕ l) → k) : ωStd l k v w = v ⬝ᵥ (Matrix.J l k).mulVec w := by
  simp [ωStd, Matrix.toLinearMap₂'_apply']

lemma toLinearMap₂'_mulVec_mulVec {n : Type} [Fintype n] [DecidableEq n]
    (M g : Matrix n n k) (v w : n → k) :
    Matrix.toLinearMap₂' k M (g.mulVec v) (g.mulVec w) =
      Matrix.toLinearMap₂' k (gᵀ * M * g) v w := by
  have := congr($(Matrix.toLinearMap₂'_comp (R := k) M g g) v w)
  simpa using this

/-- The matrices preserving the bilinear form `toLinearMap₂' M` are those with `gᵀ M g = M`. -/
lemma forall_toLinearMap₂'_eq_iff {n : Type} [Fintype n] [DecidableEq n]
    (M g : Matrix n n k) :
    (∀ v w : n → k, Matrix.toLinearMap₂' k M (g.mulVec v) (g.mulVec w) =
      Matrix.toLinearMap₂' k M v w) ↔ gᵀ * M * g = M := by
  simp only [toLinearMap₂'_mulVec_mulVec]
  constructor
  · intro h
    have hinj : Function.Injective (Matrix.toLinearMap₂' (n := n) (m := n) (S₁ := k) (S₂ := k) k
        (N₂ := k)) := (Matrix.toLinearMap₂' k).injective
    apply hinj
    exact LinearMap.ext₂ fun v w => h v w
  · intro h v w; rw [h]

lemma mem_spGroup_ωStd_iff (g : Matrix.GeneralLinearGroup (l ⊕ l) k) :
    g ∈ AlgebraicGeometry.GroupScheme.spGroup k (l ⊕ l) (ωStd l k) ↔
      (g : Matrix (l ⊕ l) (l ⊕ l) k) ∈ Matrix.symplecticGroup l k := by
  rw [SymplecticGroup.mem_iff', ← forall_toLinearMap₂'_eq_iff]
  constructor
  · intro h v w
    simpa [ωStd] using h ![v, w]
  · intro h vs
    simpa [ωStd] using h (vs 0) (vs 1)

/-- `Sp(V, ω_std)` as a group of points is Mathlib's `Matrix.symplecticGroup`. -/
noncomputable def spGroupStdEquiv :
    AlgebraicGeometry.GroupScheme.spGroup k (l ⊕ l) (ωStd l k) ≃*
      Matrix.symplecticGroup l k where
  toFun g := ⟨g.1.1, (mem_spGroup_ωStd_iff l k g.1).1 g.2⟩
  invFun A :=
    ⟨⟨A.1, (A⁻¹ : Matrix.symplecticGroup l k).1,
      congrArg Subtype.val (mul_inv_cancel A),
      congrArg Subtype.val (inv_mul_cancel A)⟩,
      (mem_spGroup_ωStd_iff l k _).2 A.2⟩
  left_inv g := by ext; rfl
  right_inv A := by ext; rfl
  map_mul' g h := by ext; rfl

lemma spGroupStdEquiv_apply_coe (g : AlgebraicGeometry.GroupScheme.spGroup k (l ⊕ l) (ωStd l k)) :
    ((spGroupStdEquiv l k g : Matrix.symplecticGroup l k) : Matrix (l ⊕ l) (l ⊕ l) k) =
      (g.1 : Matrix.GeneralLinearGroup (l ⊕ l) k) := rfl

end Symplectic

section Orthogonal

variable (l : Type) [Fintype l] [DecidableEq l] (k : Type*) [Field k]

/-- The Gram matrix `∑ i, E_{i, i'}` of the standard quadratic form of type `D`. -/
def gramD : Matrix (l ⊕ l) (l ⊕ l) k := Matrix.fromBlocks 0 1 0 0

/-- The standard split quadratic form of type `D` on `k^{l ⊕ l}`: `q_D(x) = ∑ i, x_i x_{i'}`. -/
noncomputable def qD : QuadraticForm k ((l ⊕ l) → k) :=
  LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' k (gramD l k))

lemma qD_apply (x : (l ⊕ l) → k) : qD l k x = ∑ i, x (Sum.inl i) * x (Sum.inr i) := by
  simp [qD, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply',
    dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.one_apply, gramD, Matrix.fromBlocks]

/-- The Gram matrix of `q_B`: `E_{00} + ∑ i, E_{i, i'}`. -/
def gramB : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k :=
  Matrix.of fun a b => match a, b with
    | none, none => 1
    | some a, some b => gramD l k a b
    | _, _ => 0

/-- The standard quadratic form of type `B` on `k^{Option (l ⊕ l)}`: `q_B(x) = x_0² + q_D(x|…)`. -/
noncomputable def qB : QuadraticForm k (Option (l ⊕ l) → k) :=
  LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' k (gramB l k))

lemma qB_apply (x : Option (l ⊕ l) → k) :
    qB l k x = x none ^ 2 + ∑ i, x (some (Sum.inl i)) * x (some (Sum.inr i)) := by
  simp [qB, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply',
    dotProduct, Fintype.sum_sum_type, Fintype.sum_option, Matrix.mulVec, Matrix.one_apply, gramB, gramD,
    Matrix.fromBlocks, pow_two]

lemma qB_apply_eq_qD (x : Option (l ⊕ l) → k) :
    qB l k x = x none ^ 2 + qD l k (fun a => x (some a)) := by
  rw [qB_apply, qD_apply]

lemma polar_qD (x y : (l ⊕ l) → k) :
    polar (qD l k) x y = ∑ i, (x (Sum.inl i) * y (Sum.inr i) + y (Sum.inl i) * x (Sum.inr i)) := by
  have : ∑ i, (x (Sum.inl i) + y (Sum.inl i)) * (x (Sum.inr i) + y (Sum.inr i)) =
      ∑ i, x (Sum.inl i) * x (Sum.inr i) + ∑ i, y (Sum.inl i) * y (Sum.inr i) +
        ∑ i, (x (Sum.inl i) * y (Sum.inr i) + y (Sum.inl i) * x (Sum.inr i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [polar, qD_apply, Pi.add_apply]
  linear_combination this

lemma polar_qB (x y : Option (l ⊕ l) → k) :
    polar (qB l k) x y = 2 * x none * y none +
      ∑ i, (x (some (Sum.inl i)) * y (some (Sum.inr i)) +
        y (some (Sum.inl i)) * x (some (Sum.inr i))) := by
  have : ∑ i, (x (some (Sum.inl i)) + y (some (Sum.inl i))) *
        (x (some (Sum.inr i)) + y (some (Sum.inr i))) =
      ∑ i, x (some (Sum.inl i)) * x (some (Sum.inr i)) +
        ∑ i, y (some (Sum.inl i)) * y (some (Sum.inr i)) +
        ∑ i, (x (some (Sum.inl i)) * y (some (Sum.inr i)) +
          y (some (Sum.inl i)) * x (some (Sum.inr i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [polar, qB_apply, Pi.add_apply]
  linear_combination this

lemma polar_eq_zero_of_polarBilin_eq_zero {V : Type*} [AddCommGroup V] [Module k V]
    {Q : QuadraticForm k V} {v : V} (h : Q.polarBilin v = 0) (y : V) : polar Q v y = 0 := by
  have := congr($h y)
  simpa [QuadraticMap.polarBilin_apply_apply] using this

lemma qD_nonsingular : (qD l k).IsNonsingular := by
  intro v _ hv
  have h := polar_eq_zero_of_polarBilin_eq_zero k hv
  funext a
  rcases a with i | i
  · have := h (Pi.single (Sum.inr i) 1)
    simp [polar_qD, Pi.single_apply] at this
    simpa using this
  · have := h (Pi.single (Sum.inl i) 1)
    simp [polar_qD, Pi.single_apply] at this
    simpa using this

/-- A vector in the polar radical of `q_B` has no component outside `k e_0`, and its `e_0`
component `c` satisfies `2c = 0`. -/
lemma polarBilin_qB_eq_zero_iff (v : Option (l ⊕ l) → k) :
    (qB l k).polarBilin v = 0 ↔ (∀ a, v (some a) = 0) ∧ 2 * v none = 0 := by
  constructor
  · intro hv
    have h := polar_eq_zero_of_polarBilin_eq_zero k hv
    refine ⟨?_, ?_⟩
    · rintro (i | i)
      · have := h (Pi.single (some (Sum.inr i)) 1)
        simpa [polar_qB, Pi.single_apply, Finset.sum_add_distrib] using this
      · have := h (Pi.single (some (Sum.inl i)) 1)
        simpa [polar_qB, Pi.single_apply, Finset.sum_add_distrib] using this
    · have := h (Pi.single none 1)
      simpa [polar_qB, Pi.single_apply] using this
  · rintro ⟨h1, h2⟩
    ext y
    simp [QuadraticMap.polarBilin_apply_apply, polar_qB, h1, h2]

lemma qB_nonsingular : (qB l k).IsNonsingular := by
  intro v hq hv
  obtain ⟨h1, h2⟩ := (polarBilin_qB_eq_zero_iff l k v).1 hv
  have h0 : v none = 0 := by
    have : v none ^ 2 = 0 := by
      have := hq
      simpa [qB_apply, h1] using this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  funext a
  rcases a with _ | a
  · exact h0
  · exact h1 a

/-- In characteristic `≠ 2` the polar form of `q_B` is nondegenerate. -/
lemma polarBilin_qB_ker_eq_bot (h2 : (2 : k) ≠ 0) : (qB l k).polarBilin.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨h1, h3⟩ := (polarBilin_qB_eq_zero_iff l k v).1 hv
  funext a
  rcases a with _ | a
  · simpa [h2] using h3
  · exact h1 a

/-- In characteristic `2` the polar radical of `q_B` is the line `k e_0`. -/
lemma polarBilin_qB_ker_eq_span (h2 : (2 : k) = 0) :
    (qB l k).polarBilin.ker = k ∙ (Pi.single none 1 : Option (l ⊕ l) → k) := by
  ext v
  rw [LinearMap.mem_ker, polarBilin_qB_eq_zero_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h1, -⟩
    refine ⟨v none, ?_⟩
    funext a
    rcases a with _ | a <;> simp [h1]
  · rintro ⟨c, rfl⟩
    refine ⟨fun a => by simp, ?_⟩
    simp [h2]

lemma qD_nondegenerate : (qD l k).Nondegenerate where
  radical_eq_bot := (isNonsingular_iff_radical_eq_bot _).1 (qD_nonsingular l k)
  rank_rad_polar_le := by
    have : (qD l k).polarBilin.ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have h := polar_eq_zero_of_polarBilin_eq_zero k (LinearMap.mem_ker.1 hv)
      funext a
      rcases a with i | i
      · have := h (Pi.single (Sum.inr i) 1)
        simp [polar_qD, Pi.single_apply] at this
        simpa using this
      · have := h (Pi.single (Sum.inl i) 1)
        simp [polar_qD, Pi.single_apply] at this
        simpa using this
    rw [this]; simp

lemma qB_nondegenerate : (qB l k).Nondegenerate where
  radical_eq_bot := (isNonsingular_iff_radical_eq_bot _).1 (qB_nonsingular l k)
  rank_rad_polar_le := by
    have : (qB l k).polarBilin.ker ≤ k ∙ (Pi.single none 1 : Option (l ⊕ l) → k) := by
      intro v hv
      obtain ⟨h1, -⟩ := (polarBilin_qB_eq_zero_iff l k v).1 (LinearMap.mem_ker.1 hv)
      refine Submodule.mem_span_singleton.2 ⟨v none, ?_⟩
      funext a
      rcases a with _ | a <;> simp [h1]
    refine (Submodule.rank_mono this).trans ?_
    exact (rank_span_le _).trans (by simp)

end Orthogonal

section TotallySingular

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Witt-type bound.** In a finite-dimensional space with a nonsingular quadratic form, a totally
singular subspace has at most half the dimension. -/
theorem finrank_mul_two_le_of_isTotallySingular {Q : QuadraticForm k V} (hQ : Q.IsNonsingular)
    {U : Submodule k V} (hU : Q.IsTotallySingular U) :
    Module.finrank k U * 2 ≤ Module.finrank k V := by
  set g : U →ₗ[k] Module.Dual k V := Q.polarBilin ∘ₗ U.subtype with hg
  have ginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : Q.polarBilin (u : V) = 0 := hu
    have : (u : V) = 0 := hQ u (hU u u.2) h0
    exact Subtype.ext this
  set W : Submodule k (Module.Dual k V) := LinearMap.range g with hW
  have h1 : Module.finrank k W = Module.finrank k U :=
    (LinearEquiv.ofInjective g ginj).finrank_eq.symm
  have h2 : U ≤ W.dualCoannihilator := by
    intro u hu
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨u', rfl⟩
    show Q.polarBilin (u' : V) u = 0
    simpa [QuadraticMap.polarBilin_apply_apply] using hU.polar_eq_zero u'.2 hu
  have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have h4 := Submodule.finrank_mono h2
  omega

/-- There is no totally singular `3`-space in a nonsingular quadratic space of dimension `≤ 5`. -/
theorem not_isTotallySingular_of_finrank_eq_three {Q : QuadraticForm k V} (hQ : Q.IsNonsingular)
    (hV : Module.finrank k V ≤ 5) {U : Submodule k V} (hU3 : Module.finrank k U = 3) :
    ¬ Q.IsTotallySingular U := fun hU => by
  have := finrank_mul_two_le_of_isTotallySingular hQ hU
  omega

/-- In a nonsingular quadratic space of dimension `≤ 5`, totally singular subspaces have
dimension `≤ 2`. -/
theorem finrank_le_two_of_isTotallySingular {Q : QuadraticForm k V} (hQ : Q.IsNonsingular)
    (hV : Module.finrank k V ≤ 5) {U : Submodule k V} (hU : Q.IsTotallySingular U) :
    Module.finrank k U ≤ 2 := by
  have := finrank_mul_two_le_of_isTotallySingular hQ hU
  omega

end TotallySingular

section OrthogonalSum

variable {k : Type*} [Field k] {n₁ n₂ : Type} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
  [DecidableEq n₂]

/-- The orthogonal sum of quadratic forms on `k^{n₁}` and `k^{n₂}`, a form on `k^{n₁ ⊕ n₂}`. -/
def qSum (q₁ : QuadraticForm k (n₁ → k)) (q₂ : QuadraticForm k (n₂ → k)) :
    QuadraticForm k ((n₁ ⊕ n₂) → k) :=
  q₁.comp (LinearMap.funLeft k k Sum.inl) + q₂.comp (LinearMap.funLeft k k Sum.inr)

@[simp] lemma qSum_apply
    {k : Type*} [Field k] {n₁ n₂ : Type}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (q₁ : QuadraticForm k (n₁ → k)) (q₂ : QuadraticForm k (n₂ → k))
    (x : (n₁ ⊕ n₂) → k) : qSum q₁ q₂ x = q₁ (fun i => x (Sum.inl i)) + q₂ (fun i => x (Sum.inr i)) :=
  rfl

/-- The orthogonal sum of bilinear forms. -/
def ωSum (ω₁ : LinearMap.BilinForm k (n₁ → k)) (ω₂ : LinearMap.BilinForm k (n₂ → k)) :
    LinearMap.BilinForm k ((n₁ ⊕ n₂) → k) :=
  ω₁.compl₁₂ (LinearMap.funLeft k k Sum.inl) (LinearMap.funLeft k k Sum.inl) +
    ω₂.compl₁₂ (LinearMap.funLeft k k Sum.inr) (LinearMap.funLeft k k Sum.inr)

@[simp] lemma ωSum_apply
    {k : Type*} [Field k] {n₁ n₂ : Type}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (ω₁ : LinearMap.BilinForm k (n₁ → k)) (ω₂ : LinearMap.BilinForm k (n₂ → k))
    (x y : (n₁ ⊕ n₂) → k) : ωSum ω₁ ω₂ x y =
      ω₁ (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) +
        ω₂ (fun i => x (Sum.inr i)) (fun i => y (Sum.inr i)) := rfl

/-- The block-diagonal element `diag(g₁, g₂)` of `GL(n₁ ⊕ n₂)`. -/
def blockDiagGL (g₁ : Matrix.GeneralLinearGroup n₁ k) (g₂ : Matrix.GeneralLinearGroup n₂ k) :
    Matrix.GeneralLinearGroup (n₁ ⊕ n₂) k where
  val := Matrix.fromBlocks g₁.1 0 0 g₂.1
  inv := Matrix.fromBlocks g₁⁻¹.1 0 0 g₂⁻¹.1
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    simp
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    simp

lemma blockDiagGL_mulVec (g₁ : Matrix.GeneralLinearGroup n₁ k)
    (g₂ : Matrix.GeneralLinearGroup n₂ k) (x : (n₁ ⊕ n₂) → k) :
    (blockDiagGL g₁ g₂).1.mulVec x =
      Sum.elim (g₁.1.mulVec fun i => x (Sum.inl i)) (g₂.1.mulVec fun i => x (Sum.inr i)) := by
  funext a
  rcases a with i | i <;>
    simp [blockDiagGL, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec] <;> rfl

/-- The block-diagonal homomorphism `GL(n₁) × GL(n₂) → GL(n₁ ⊕ n₂)`. -/
def blockDiagHom : Matrix.GeneralLinearGroup n₁ k × Matrix.GeneralLinearGroup n₂ k →*
    Matrix.GeneralLinearGroup (n₁ ⊕ n₂) k where
  toFun p := blockDiagGL p.1 p.2
  map_one' := by ext1; simp [blockDiagGL]
  map_mul' p q := by
    apply Units.ext
    show Matrix.fromBlocks (p.1 * q.1).1 0 0 (p.2 * q.2).1 =
      Matrix.fromBlocks p.1.1 0 0 p.2.1 * Matrix.fromBlocks q.1.1 0 0 q.2.1
    rw [Matrix.fromBlocks_multiply]
    simp

/-- **Block-sum isometries.** `diag(g₁, g₂)` lies in `O(q₁ ⊕ q₂)` when `gᵢ ∈ O(qᵢ)`. -/
lemma blockDiagGL_mem_oGroup {q₁ : QuadraticForm k (n₁ → k)} {q₂ : QuadraticForm k (n₂ → k)}
    {g₁ : Matrix.GeneralLinearGroup n₁ k} {g₂ : Matrix.GeneralLinearGroup n₂ k}
    (h₁ : g₁ ∈ AlgebraicGeometry.GroupScheme.oGroup k n₁ q₁)
    (h₂ : g₂ ∈ AlgebraicGeometry.GroupScheme.oGroup k n₂ q₂) :
    blockDiagGL g₁ g₂ ∈ AlgebraicGeometry.GroupScheme.oGroup k (n₁ ⊕ n₂) (qSum q₁ q₂) := by
  intro vs
  have e1 := h₁ (fun _ => fun i => vs 0 (Sum.inl i))
  have e2 := h₂ (fun _ => fun i => vs 0 (Sum.inr i))
  simp only [blockDiagGL_mulVec, qSum_apply, Sum.elim_inl, Sum.elim_inr] at e1 e2 ⊢
  rw [e1, e2]

/-- `diag(g₁, g₂)` lies in `Sp(ω₁ ⊕ ω₂)` when `gᵢ ∈ Sp(ωᵢ)`. -/
lemma blockDiagGL_mem_spGroup {ω₁ : LinearMap.BilinForm k (n₁ → k)}
    {ω₂ : LinearMap.BilinForm k (n₂ → k)}
    {g₁ : Matrix.GeneralLinearGroup n₁ k} {g₂ : Matrix.GeneralLinearGroup n₂ k}
    (h₁ : g₁ ∈ AlgebraicGeometry.GroupScheme.spGroup k n₁ ω₁)
    (h₂ : g₂ ∈ AlgebraicGeometry.GroupScheme.spGroup k n₂ ω₂) :
    blockDiagGL g₁ g₂ ∈ AlgebraicGeometry.GroupScheme.spGroup k (n₁ ⊕ n₂) (ωSum ω₁ ω₂) := by
  intro vs
  have e := h₁ (fun j => fun i => vs j (Sum.inl i))
  have e' := h₂ (fun j => fun i => vs j (Sum.inr i))
  simp only [blockDiagGL_mulVec, ωSum_apply, Sum.elim_inl, Sum.elim_inr] at e e' ⊢
  rw [e, e']

end OrthogonalSum

end ClassicalForms

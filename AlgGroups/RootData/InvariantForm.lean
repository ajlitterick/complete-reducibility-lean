/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Invariant forms on root data: Gram matrices and orthogonality

Abstract linear algebra for a positive definite form `B` that is invariant under the reflections
of a root datum (equivalently, a form for which `B(v, α_i^∨) = (B(α_i^∨, α_i^∨)/2) α_i(v)`).

* Gram data of a Cartan matrix `K` (`K i j = ⟨α_i, α_j^∨⟩`): `gramOfCartan K s` is the matrix
  `(α_i, α_j) = K i j * s j` for a symmetriser `s` (`s j = (α_j, α_j)/2`), `IsCartanSymmetriser`
  characterises the admissible `s`, `coweightGram K s` is the Gram matrix of the fundamental
  coweights (the inverse of `gramOfCartan K s`) and `gramNormSq` the associated quadratic form.
* For a symmetric positive definite form `B`, functionals `f_i` and vectors `c_i` with
  `f_i c_i = 2` and `B(v, c_i) = (B(c_i, c_i)/2) f_i v`, the scalars `2 / B(c_i, c_i)` form a positive
  symmetriser of the matrix `f_i c_j`, and `B(ω_i, ω_j) = coweightGram K s i j` for the fundamental
  coweights `ω_i` in the span of the `c_j` (`coweight_inner_eq_coweightGram`).
* Orthogonality: a vector killed by a root's coroot functional is orthogonal to that root for an
  invariant form, and the Kempf-type inequality `(ℓ t)² / B(γ,γ) ≤ ℓ² / B(ω,ω)` for
  `γ = t ω + γ'` with `B(ω, γ') = 0` (Kempf, "Instability in invariant theory", Ann. of Math. 1978).
In the root pairing version, "root" vectors live in `M` and the functionals are the `coroot'`s;
to use it on the cocharacter side apply it to `P.flip`.
-/

open Matrix

namespace AlgebraicGeometry.GroupScheme


/-! ### Gram matrices of a Cartan matrix -/

/-- Gram matrix `(α_i, α_j) = K i j * s j` of the simple roots, for a Cartan matrix `K`. -/
def gramOfCartan {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (K i j : ℚ) * s j

/-- `s` is a positive symmetriser of the Cartan matrix `K`. -/
def IsCartanSymmetriser {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℚ) : Prop :=
  (∀ i, 0 < s i) ∧ ∀ i j, (K i j : ℚ) * s j = (K j i : ℚ) * s i

/-- Gram matrix of the fundamental coweights. -/
noncomputable def coweightGram {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ := (gramOfCartan K s)⁻¹

/-- Squared norm of a vector with coordinates `v` for the Gram matrix `G`. -/
def gramNormSq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℚ := v ⬝ᵥ (G *ᵥ v)

lemma gramOfCartan_smul {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℚ) (c : ℚ) :
    gramOfCartan K (c • s) = c • gramOfCartan K s := by
  ext i j; simp [gramOfCartan]; ring

lemma coweightGram_eq_smul {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (s0 : Fin n → ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : gramOfCartan K s0 * M = 1)
    (huniq : ∀ s : Fin n → ℚ, IsCartanSymmetriser K s → ∃ c : ℚ, 0 < c ∧ s = c • s0)
    (s : Fin n → ℚ) (hs : IsCartanSymmetriser K s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram K s = c • M := by
  obtain ⟨c, hc, rfl⟩ := huniq s hs
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  unfold coweightGram
  rw [gramOfCartan_smul]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM, mul_inv_cancel₀ hc.ne', one_smul]

lemma coweightGram_eq_of_gramOfCartan_mul_eq_one {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (s0 : Fin n → ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : gramOfCartan K s0 * M = 1) :
    coweightGram K s0 = M :=
  Matrix.inv_eq_right_inv hM

lemma gramNormSq_smul {n : ℕ} (c : ℚ) (G : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    gramNormSq (c • G) v = c * gramNormSq G v := by
  simp [gramNormSq, Matrix.smul_mulVec, dotProduct_smul]

/-! ### Symmetrisers and coweight Gram matrices of an invariant form -/

section CoweightGram

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)
variable {n : ℕ} (f : Fin n → V →ₗ[ℚ] ℚ) (c : Fin n → V)

private lemma bilin_self_pos_of_apply_eq_two (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hc2 : ∀ i, f i (c i) = 2) (i : Fin n) :
    0 < B (c i) (c i) := by
  refine hpos _ fun h => ?_
  have := hc2 i
  rw [h, map_zero] at this
  norm_num at this

lemma isCartanSymmetriser_of_bilinForm (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hc2 : ∀ i, f i (c i) = 2) (hB : ∀ i v, B v (c i) = B (c i) (c i) / 2 * f i v)
    (K : Matrix (Fin n) (Fin n) ℤ) (hK : ∀ i j, (K i j : ℚ) = f i (c j)) :
    IsCartanSymmetriser K (fun i => 2 / B (c i) (c i)) := by
  refine ⟨fun i => div_pos two_pos (bilin_self_pos_of_apply_eq_two B f c hpos hc2 i), fun i j => ?_⟩
  have hi := bilin_self_pos_of_apply_eq_two B f c hpos hc2 i
  have hj := bilin_self_pos_of_apply_eq_two B f c hpos hc2 j
  have e1 := hB i (c j)
  have e2 := hB j (c i)
  rw [hsymm (c j) (c i)] at e1
  rw [hK, hK]
  field_simp
  linear_combination (-2 : ℚ) * e1 + 2 * e2

/-- Coordinates of an element of the span of the `c_j` (killed by all `f_l` ⇒ zero). -/
private lemma eq_zero_of_mem_span_of_forall (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : ∀ i v, B v (c i) = B (c i) (c i) / 2 * f i v)
    {z : V} (hz : z ∈ Submodule.span ℚ (Set.range c)) (hf : ∀ l, f l z = 0) : z = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  by_contra h
  have hp := hpos _ h
  have : B (∑ i, a i • c i) (∑ i, a i • c i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hB i, hf i]
    simp
  linarith

lemma eq_sum_apply_smul_of_posDef (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : ∀ i v, B v (c i) = B (c i) (c i) / 2 * f i v)
    (ω : Fin n → V) (hωs : ∀ i, ω i ∈ Submodule.span ℚ (Set.range c))
    (hω : ∀ i j, f j (ω i) = if j = i then 1 else 0)
    {y : V} (hy : y ∈ Submodule.span ℚ (Set.range c)) :
    y = ∑ i, f i y • ω i := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_span_of_forall B f c hpos hB
    (Submodule.sub_mem _ hy (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hωs i)))
    fun l => ?_
  simp [map_sum, hω]

lemma coweight_inner_eq_coweightGram (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hc2 : ∀ i, f i (c i) = 2) (hB : ∀ i v, B v (c i) = B (c i) (c i) / 2 * f i v)
    (K : Matrix (Fin n) (Fin n) ℤ) (hK : ∀ i j, (K i j : ℚ) = f i (c j))
    (ω : Fin n → V) (hωs : ∀ i, ω i ∈ Submodule.span ℚ (Set.range c))
    (hω : ∀ i j, f j (ω i) = if j = i then 1 else 0) (i j : Fin n) :
    B (ω i) (ω j) = coweightGram K (fun i => 2 / B (c i) (c i)) i j := by
  have hG : gramOfCartan K (fun i => 2 / B (c i) (c i)) * Matrix.of (fun i j => B (ω i) (ω j)) = 1 := by
    ext l m
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hωs m)
    have hBω : ∀ j, B (ω j) (ω m) = a j * (B (c j) (c j) / 2) := by
      intro j
      rw [← ha, map_sum, Finset.sum_eq_single j]
      · rw [map_smul, hB, hω]; simp
      · intro k _ hk
        rw [map_smul, hB, hω, ite_eq_right_iff.2 (fun h => absurd h hk)]; simp
      · simp
    have hfl : f l (ω m) = ∑ j, a j * f l (c j) := by
      rw [← ha, map_sum]; simp
    simp only [Matrix.mul_apply, gramOfCartan, of_apply, hBω, hK]
    rw [Matrix.one_apply, ← hω m l, hfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (bilin_self_pos_of_apply_eq_two B f c hpos hc2 j).ne'
    field_simp
  unfold coweightGram
  rw [Matrix.inv_eq_right_inv hG]
  rfl

lemma bilin_sum_smul_eq_gramNormSq (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hc2 : ∀ i, f i (c i) = 2) (hB : ∀ i v, B v (c i) = B (c i) (c i) / 2 * f i v)
    (K : Matrix (Fin n) (Fin n) ℤ) (hK : ∀ i j, (K i j : ℚ) = f i (c j))
    (ω : Fin n → V) (hωs : ∀ i, ω i ∈ Submodule.span ℚ (Set.range c))
    (hω : ∀ i j, f j (ω i) = if j = i then 1 else 0) (Δ : Fin n → ℚ) :
    B (∑ i, Δ i • ω i) (∑ i, Δ i • ω i) = gramNormSq (coweightGram K (fun i => 2 / B (c i) (c i))) Δ := by
  simp only [gramNormSq, dotProduct, mulVec, ← coweight_inner_eq_coweightGram B f c hpos hc2 hB K hK ω hωs hω,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma exists_fundamentalCoweights_of_det_ne_zero (K : Matrix (Fin n) (Fin n) ℤ) (hK : ∀ i j, (K i j : ℚ) = f i (c j))
    (hdet : IsUnit (K.map (Int.cast : ℤ → ℚ)).det) :
    ∃ ω : Fin n → V, (∀ i, ω i ∈ Submodule.span ℚ (Set.range c)) ∧
      ∀ i j, f j (ω i) = if j = i then 1 else 0 := by
  set M := (K.map (Int.cast : ℤ → ℚ))⁻¹
  refine ⟨fun i => ∑ j, M j i • c j, fun i => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), fun i l => ?_⟩
  have h := congr_fun (congr_fun (Matrix.mul_nonsing_inv _ hdet) l) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, ← hK, map_apply, mul_comm]

end CoweightGram

/-! ### Orthogonality and the Kempf lower bound -/

section Orthogonality

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- (a) Abstract form: if the reflection `x ↦ x - f(x) • c` (with `f c = 2`) preserves a symmetric
form `B` (symmetry is not needed), and `f x = 0`, then `B x c = 0`. -/
theorem bilinForm_eq_zero_of_reflection_invariant [NoZeroDivisors R] [NeZero (2 : R)]
    (B : LinearMap.BilinForm R V) (f : V →ₗ[R] R) (c : V) (hfc : f c = 2)
    (hrefl : ∀ x y : V, B (x - f x • c) (y - f y • c) = B x y) {x : V} (hx : f x = 0) :
    B x c = 0 := by
  have h := hrefl x c
  rw [hx, hfc] at h
  simp only [zero_smul, sub_zero, map_sub, map_smul,
    smul_eq_mul] at h
  have : (2 : R) * B x c = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left (NeZero.ne 2)

end Orthogonality

section RootPairing

open Module

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- (a) For a root pairing with an invariant form: `x` killed by the coroot functional of `i`
is `B`-orthogonal to the root `i`. -/
theorem invariantForm_root_eq_zero_of_coroot_eq_zero {P : RootPairing ι R M N} (B : P.InvariantForm) {x : M} {i : ι}
    (hx : P.coroot' i x = 0) : B.form x (P.root i) = 0 := by
  refine bilinForm_eq_zero_of_reflection_invariant B.form (P.coroot' i) (P.root i) ?_ ?_ hx
  · simp
  · intro u v
    have := B.apply_reflection_reflection i u v
    rwa [RootPairing.reflection_apply, RootPairing.reflection_apply] at this

/-- (a) Span version: `x` killed by the coroot functionals of all `i ∈ S` is `B`-orthogonal to
the span of those roots. -/
theorem invariantForm_eq_zero_of_mem_span_root {P : RootPairing ι R M N} (B : P.InvariantForm) {x : M}
    {S : Set ι} (hx : ∀ i ∈ S, P.coroot' i x = 0) {v : M}
    (hv : v ∈ Submodule.span R (P.root '' S)) : B.form x v = 0 := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact invariantForm_root_eq_zero_of_coroot_eq_zero B (hx i hi)
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

end RootPairing

section Inequality

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- (b) Squared form of the bound: if `B` is positive definite, `B ω γ' = 0`, `ω ≠ 0`,
`γ = t • ω + γ'`, then `(ℓ t)² / B γ γ ≤ ℓ² / B ω ω`. -/
theorem sq_div_le_of_orthogonal_decomp (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) {ω γ' γ : V} {t : K} (hω : ω ≠ 0)
    (horth : B ω γ' = 0) (hγ : γ = t • ω + γ') (ℓ : K) :
    (ℓ * t) ^ 2 / B γ γ ≤ ℓ ^ 2 / B ω ω := by
  have hωω : 0 < B ω ω := hpos ω hω
  have h1 : B γ' ω = 0 := by rw [← hB.eq ω γ']; simpa using horth
  have hγγ : B γ γ = t ^ 2 * B ω ω + B γ' γ' := by
    subst hγ
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      horth, h1]
    ring
  have hγ'0 : 0 ≤ B γ' γ' := by
    by_cases h : γ' = 0
    · simp [h]
    · exact (hpos _ h).le
  by_cases ht : t = 0
  · subst ht
    have h0 : (ℓ * 0) ^ 2 = 0 := by ring
    rw [h0, zero_div]
    have : 0 < B ω ω := hωω
    positivity
  have hγpos : 0 < B γ γ := by
    rw [hγγ]; have : 0 < t ^ 2 := by positivity
    nlinarith
  rw [div_le_div_iff₀ hγpos hωω]
  have : ℓ ^ 2 * B γ γ = ℓ ^ 2 * (t ^ 2 * B ω ω) + ℓ ^ 2 * B γ' γ' := by rw [hγγ]; ring
  have h2 : 0 ≤ ℓ ^ 2 * B γ' γ' := by positivity
  nlinarith

/-- (b) Packaged form: with `m = ℓ t` and `κ = m / √B γ γ`, `κ² ≤ ℓ² / B ω ω`. -/
theorem div_sq_le_of_orthogonal_decomp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) {ω γ' γ : V} {t : K} (hω : ω ≠ 0)
    (horth : B ω γ' = 0) (hγ : γ = t • ω + γ') (ℓ : K) (r : K) (hr : r * r = B γ γ) :
    ((ℓ * t) / r) ^ 2 ≤ ℓ ^ 2 / B ω ω := by
  have := sq_div_le_of_orthogonal_decomp B hB hpos hω horth hγ ℓ
  have h2 : (ℓ * t / r) ^ 2 = (ℓ * t) ^ 2 / (r * r) := by rw [div_pow, sq r]
  rw [h2, hr]
  exact this

end Inequality

end AlgebraicGeometry.GroupScheme

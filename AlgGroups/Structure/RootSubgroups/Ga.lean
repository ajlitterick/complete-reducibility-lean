/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Linear
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# Recognising `𝔾ₐ`: a polynomial Hopf algebra with a primitive generator

Let `B` be a commutative bialgebra over a commutative ring `k` (a field in the graded part) and
`x ∈ B`.

* `bialgEquivGaHopfOfPrimitive`: if `Δ x = x ⊗ 1 + 1 ⊗ x` and `k[X] → B`, `X ↦ x`, is bijective,
  then this map is an equivalence of bialgebras `GaHopf k ≃ₐc[k] B`.  (The counit condition
  `ε x = 0` is deduced.)
* `comul_eq_of_graded`: the degree argument.  Suppose `k[X] → B`, `X ↦ x`, is bijective, `B` has an
  `ℕ`-grading `𝒜` as an algebra (`GradedAlgebra 𝒜`) with `x ∈ 𝒜 n₀`, `n₀ > 0`, and `Δ` is graded in the
  sense that `Δ (𝒜 n) ⊆ ∑_{i+j=n} 𝒜 i ⊗ 𝒜 j`
  (`GradedComul`).  Then `Δ x = x ⊗ 1 + 1 ⊗ x`.  The hypothesis `𝒜 0 = k` is not needed: it is a
  consequence of the other hypotheses.
* `bialgEquivGaHopfOfGraded`: the two combined.
-/

open scoped TensorProduct Polynomial

namespace AlgebraicGeometry

namespace GroupScheme

universe u

section Primitive

variable {k : Type u} {B : Type*} [CommRing k] [CommRing B] [Bialgebra k B]

/-- `GaHopf.aeval k x` is bijective as soon as `Polynomial.aeval x` is. -/
lemma gaHopf_aeval_bijective {x : B} (h : Function.Bijective (Polynomial.aeval (R := k) x)) :
    Function.Bijective (GaHopf.aeval k x) := by
  have : (GaHopf.aeval k x : GaHopf k → B) =
      (Polynomial.aeval (R := k) x) ∘ (GaHopf.equivPoly k).symm := rfl
  rw [this]
  exact h.comp (GaHopf.equivPoly k).symm.bijective

/-- If `x ∈ B` is primitive and generates `B` freely as a polynomial algebra, then
`GaHopf k ≃ₐc[k] B`. -/
noncomputable def bialgEquivGaHopfOfPrimitive (x : B)
    (hx : CoalgebraStruct.comul (R := k) x = x ⊗ₜ[k] (1 : B) + (1 : B) ⊗ₜ[k] x)
    (hε : CoalgebraStruct.counit (R := k) x = 0)
    (h : Function.Bijective (Polynomial.aeval (R := k) x)) :
    GaHopf k ≃ₐc[k] B :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofBijective (GaHopf.aeval k x) (gaHopf_aeval_bijective h))
    (by
      apply GaHopf.algHom_ext k
      simp [hε])
    (by
      apply GaHopf.algHom_ext k
      simp [hx])

lemma bialgEquivGaHopfOfPrimitive_apply_X (x : B)
    (hx : CoalgebraStruct.comul (R := k) x = x ⊗ₜ[k] (1 : B) + (1 : B) ⊗ₜ[k] x)
    (hε : CoalgebraStruct.counit (R := k) x = 0)
    (h : Function.Bijective (Polynomial.aeval (R := k) x)) :
    bialgEquivGaHopfOfPrimitive x hx hε h (GaHopf.X k) = x := by
  change GaHopf.aeval k x (GaHopf.X k) = x
  simp

/-- `x` and `1` are linearly independent when `k[X] → B` is injective. -/
lemma indep_of_injective {x : B} (h : Function.Injective (Polynomial.aeval (R := k) x))
    {s t : k} (hst : s • x + t • (1 : B) = 0) : s = 0 ∧ t = 0 := by
  have h0 : Polynomial.aeval (R := k) x (Polynomial.C s * Polynomial.X + Polynomial.C t) =
      Polynomial.aeval (R := k) x 0 := by
    simpa [Algebra.smul_def] using hst
  have := h h0
  have h1 := congrArg (fun p => p.coeff 1) this
  have h2 := congrArg (fun p => p.coeff 0) this
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- A primitive element is killed by the counit. -/
lemma counit_eq_zero_of_primitive {x : B}
    (hx : CoalgebraStruct.comul (R := k) x = x ⊗ₜ[k] (1 : B) + (1 : B) ⊗ₜ[k] x) :
    CoalgebraStruct.counit (R := k) x = 0 := by
  have h := Coalgebra.lTensor_counit_comul (R := k) x
  rw [hx] at h
  simp only [map_add, LinearMap.lTensor_tmul, Bialgebra.counit_one] at h
  have h2 := congrArg (TensorProduct.rid k B) h
  simp only [map_add, TensorProduct.rid_tmul, one_smul] at h2
  have h3 : CoalgebraStruct.counit (R := k) x • (1 : B) = 0 := by
    simpa using h2
  have h4 := congrArg (CoalgebraStruct.counit (R := k)) h3
  simpa using h4

end Primitive

section Graded

variable {k : Type u} {B : Type*} [Field k] [CommRing B] [Bialgebra k B]

/-- The comultiplication of `B` is graded for the family of submodules `𝒜`:
`Δ (𝒜 n) ⊆ ∑_{i+j=n} 𝒜 i ⊗ 𝒜 j`. -/
def GradedComul (𝒜 : ℕ → Submodule k B) : Prop :=
  ∀ n, ∀ b ∈ 𝒜 n, CoalgebraStruct.comul (R := k) b ∈
    ⨆ p ∈ Finset.antidiagonal n, Submodule.map₂ (TensorProduct.mk k B B) (𝒜 p.1) (𝒜 p.2)

variable (𝒜 : ℕ → Submodule k B) [GradedAlgebra 𝒜] {x : B} {n₀ : ℕ}

/-- In a graded algebra generated freely by a homogeneous `x` of degree `n₀ > 0`, a polynomial in
`x` lying in degree `i` only involves the monomials `x ^ m` with `m * n₀ = i`. -/
lemma coeff_eq_zero_of_mem_graded (hn₀ : 0 < n₀) (hx : x ∈ 𝒜 n₀)
    (hinj : Function.Injective (Polynomial.aeval (R := k) x))
    {i : ℕ} {f : k[X]} (hb : Polynomial.aeval x f ∈ 𝒜 i) {m : ℕ} (hm : m * n₀ ≠ i) :
    f.coeff m = 0 := by
  by_contra hc
  have hmem : ∀ m' : ℕ, ∀ c : k, c • x ^ m' ∈ 𝒜 (m' * n₀) := fun m' c =>
    Submodule.smul_mem _ c (by simpa using SetLike.pow_mem_graded m' hx)
  have key : GradedRing.proj 𝒜 (m * n₀) (Polynomial.aeval x f) = 0 := by
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 hb (Ne.symm hm)
  rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_eq_single m] at key
  · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (hmem m _)] at key
    have : Polynomial.aeval (R := k) x (Polynomial.monomial m (f.coeff m)) =
        Polynomial.aeval (R := k) x 0 := by
      simpa [Polynomial.aeval_monomial, Algebra.smul_def] using key
    have h2 := hinj this
    rw [Polynomial.monomial_eq_zero_iff] at h2
    exact hc h2
  · intro m' _ hm'
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 (hmem m' _)
      (fun h => hm' (Nat.eq_of_mul_eq_mul_right hn₀ h))
  · intro hm'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))) hm'

lemma mem_graded_zero (hn₀ : 0 < n₀) (hx : x ∈ 𝒜 n₀)
    (h : Function.Bijective (Polynomial.aeval (R := k) x)) {b : B} (hb : b ∈ 𝒜 0) :
    ∃ c : k, b = c • (1 : B) := by
  obtain ⟨f, rfl⟩ := h.2 b
  refine ⟨f.coeff 0, ?_⟩
  have : f = Polynomial.C (f.coeff 0) := by
    ext n
    rw [Polynomial.coeff_C]
    split_ifs with hn
    · rw [hn]
    · exact coeff_eq_zero_of_mem_graded 𝒜 hn₀ hx h.1 hb (by
        intro h'
        rcases Nat.mul_eq_zero.1 h' with h'' | h''
        · exact hn h''
        · omega)
  conv_lhs => rw [this]
  simp [Algebra.smul_def]

lemma mem_graded_top (hn₀ : 0 < n₀) (hx : x ∈ 𝒜 n₀)
    (h : Function.Bijective (Polynomial.aeval (R := k) x)) {b : B} (hb : b ∈ 𝒜 n₀) :
    ∃ c : k, b = c • x := by
  obtain ⟨f, rfl⟩ := h.2 b
  refine ⟨f.coeff 1, ?_⟩
  have : f = Polynomial.C (f.coeff 1) * Polynomial.X := by
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs with hn
    · rw [← hn, mul_one]
    · rw [mul_zero]
      exact coeff_eq_zero_of_mem_graded 𝒜 hn₀ hx h.1 hb (by
        intro h'
        apply hn
        symm
        have : n * n₀ = 1 * n₀ := by omega
        exact Nat.eq_of_mul_eq_mul_right hn₀ this.symm)
  conv_lhs => rw [this]
  simp [Algebra.smul_def]

lemma mem_graded_between (hn₀ : 0 < n₀) (hx : x ∈ 𝒜 n₀)
    (h : Function.Bijective (Polynomial.aeval (R := k) x)) {i : ℕ} (h0 : 0 < i) (h1 : i < n₀)
    {b : B} (hb : b ∈ 𝒜 i) : b = 0 := by
  obtain ⟨f, rfl⟩ := h.2 b
  have : f = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    refine coeff_eq_zero_of_mem_graded 𝒜 hn₀ hx h.1 hb ?_
    intro h'
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; omega
    · have : 1 * n₀ ≤ n * n₀ := Nat.mul_le_mul_right _ hn
      omega
  simp [this]

/-- **The degree argument.**  If `B = k[x]` is graded with `x` homogeneous of positive degree and
`Δ` is graded, then `x` is primitive. -/
theorem comul_eq_of_graded (hn₀ : 0 < n₀) (hx : x ∈ 𝒜 n₀)
    (h : Function.Bijective (Polynomial.aeval (R := k) x)) (hΔ : GradedComul 𝒜) :
    CoalgebraStruct.comul (R := k) x = x ⊗ₜ[k] (1 : B) + (1 : B) ⊗ₜ[k] x := by
  set S : Submodule k (B ⊗[k] B) :=
    Submodule.span k {x ⊗ₜ[k] (1 : B), (1 : B) ⊗ₜ[k] x} with hS
  have hle : (⨆ p ∈ Finset.antidiagonal n₀,
      Submodule.map₂ (TensorProduct.mk k B B) (𝒜 p.1) (𝒜 p.2)) ≤ S := by
    refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun b hb c hc => ?_
    rw [Finset.mem_antidiagonal] at hp
    obtain ⟨i, j⟩ := p
    simp only at hp hb hc
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      obtain ⟨s, rfl⟩ := mem_graded_zero 𝒜 hn₀ hx h hb
      obtain ⟨t, rfl⟩ := mem_graded_top 𝒜 hn₀ hx h
        (by have e : j = n₀ := by omega
            rwa [← e])
      have e : (TensorProduct.mk k B B) (s • (1 : B)) (t • x) = (s * t) • ((1 : B) ⊗ₜ[k] x) := by
        rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      obtain ⟨t, rfl⟩ := mem_graded_zero 𝒜 hn₀ hx h hc
      obtain ⟨s, rfl⟩ := mem_graded_top 𝒜 hn₀ hx h
        (by have e : i = n₀ := by omega
            rwa [← e])
      have e : (TensorProduct.mk k B B) (s • x) (t • (1 : B)) = (s * t) • (x ⊗ₜ[k] (1 : B)) := by
        rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · have := mem_graded_between 𝒜 hn₀ hx h hi (by omega) hb
      subst this
      simp
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hle (hΔ n₀ x hx))
  have hindep : ∀ s t : k, s • x + t • (1 : B) = 0 → s = 0 ∧ t = 0 :=
    fun s t => indep_of_injective h.1
  have h1 := Coalgebra.rTensor_counit_comul (R := k) x
  have h2 := Coalgebra.lTensor_counit_comul (R := k) x
  rw [← hab] at h1 h2
  simp only [map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    Bialgebra.counit_one] at h1 h2
  have h1' := congrArg (TensorProduct.lid k B) h1
  have h2' := congrArg (TensorProduct.rid k B) h2
  simp only [map_add, map_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul] at h1' h2'
  have hb1 : b = 1 := by
    have := (hindep (b - 1) (a * CoalgebraStruct.counit (R := k) x) (by
      linear_combination (norm := module) h1')).1
    exact sub_eq_zero.1 this
  have ha1 : a = 1 := by
    have := (hindep (a - 1) (b * CoalgebraStruct.counit (R := k) x) (by
      linear_combination (norm := module) h2')).1
    exact sub_eq_zero.1 this
  rw [← hab, ha1, hb1]
  simp

/-- Combined recognition theorem: a graded polynomial Hopf algebra `B = k[x]` with `x` homogeneous of
positive degree is isomorphic to `GaHopf k` as a bialgebra, via `X ↦ x`. -/
noncomputable def bialgEquivGaHopfOfGraded (hn₀ : 0 < n₀) (hx : x ∈ 𝒜 n₀)
    (h : Function.Bijective (Polynomial.aeval (R := k) x)) (hΔ : GradedComul 𝒜) :
    GaHopf k ≃ₐc[k] B :=
  have hp := comul_eq_of_graded 𝒜 hn₀ hx h hΔ
  bialgEquivGaHopfOfPrimitive x hp (counit_eq_zero_of_primitive hp) h

end Graded

end GroupScheme

end AlgebraicGeometry

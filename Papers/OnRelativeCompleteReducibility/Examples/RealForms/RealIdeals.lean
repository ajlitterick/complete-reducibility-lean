import Papers.OnRelativeCompleteReducibility.Rationality.Theorems
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Real structures on complex affine groups

Descent of defining ideals can be tested directly on points. This
uses both conjugates to separate the real and imaginary parts. It
does not assume that the set of real points is Zariski dense.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

section Tensor

variable [Algebra ℝ R]

theorem split_tensor (x : ℂ ⊗[ℝ] R) :
    ∃ a b : R, x = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add,
      smul_add, add_add_add_comm]⟩
  | tmul z a =>
    refine ⟨z.re • a, z.im • a, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul, Complex.real_smul,
      Complex.real_smul, smul_eq_mul, mul_one, mul_one, mul_comm Complex.I, Complex.re_add_im]

theorem complex_parts_eq_zero {x y : ℂ}
    (h : x + Complex.I * y = 0) (h' : conj x + Complex.I * conj y = 0) :
    x = 0 ∧ y = 0 := by
  have he := congrArg (starRingEnd ℂ) h'
  rw [map_add, map_mul, Complex.conj_I, starRingEnd_self_apply, starRingEnd_self_apply, map_zero] at he
  have hx : x = 0 := by linear_combination h / 2 + he / 2
  rw [hx, zero_add, mul_eq_zero] at h
  exact ⟨hx, h.resolve_left Complex.I_ne_zero⟩

theorem ideal_eq_extend_of_split (I : Ideal (ℂ ⊗[ℝ] R))
    (hs : ∀ a b : R, (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b) ∈ I →
      (1 : ℂ) ⊗ₜ[ℝ] a ∈ I ∧ (1 : ℂ) ⊗ₜ[ℝ] b ∈ I) :
    I = (I.comap (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] ℂ ⊗[ℝ] R).toRingHom).map
      (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] ℂ ⊗[ℝ] R).toRingHom := by
  refine le_antisymm ?_ Ideal.map_comap_le
  intro x hx
  obtain ⟨a, b, rfl⟩ := split_tensor x
  obtain ⟨ha, hb⟩ := hs a b hx
  let f := (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] ℂ ⊗[ℝ] R).toRingHom
  have hm (z : R) (hz : (1 : ℂ) ⊗ₜ[ℝ] z ∈ I) : (1 : ℂ) ⊗ₜ[ℝ] z ∈ (I.comap f).map f :=
    Ideal.mem_map_of_mem f (show z ∈ I.comap f from hz)
  exact add_mem (hm a ha) (Submodule.smul_of_tower_mem _ _ (hm b hb))

end Tensor

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

/-- The pointwise reality condition on a coordinate map. -/
def Paired (f : (ℂ ⊗[ℝ] R) →ₐc[ℂ] A) (x y : WithConv (A →ₐ[ℂ] ℂ)) : Prop :=
  ∀ a : R, y.ofConv (f (1 ⊗ₜ[ℝ] a)) = conj (x.ofConv (f (1 ⊗ₜ[ℝ] a)))

variable {f : (ℂ ⊗[ℝ] R) →ₐc[ℂ] A}

theorem ker_eq_extend [Algebra.FiniteType ℂ A] [_root_.IsReduced A]
    (h : ∀ x, ∃ y, Paired f x y) :
    ∃ I : Ideal R, I.IsHopfIdeal ℝ ∧
      RingHom.ker f.toAlgHom.toRingHom = extendIdeal ℝ ℂ I := by
  have he := ideal_eq_extend_of_split (RingHom.ker f.toAlgHom.toRingHom) (by
    intro a b hab
    change f _ = 0 at hab
    rw [map_add, map_smul] at hab
    have hm (x : WithConv (A →ₐ[ℂ] ℂ)) :
        x.ofConv (f (1 ⊗ₜ[ℝ] a)) + Complex.I * x.ofConv (f (1 ⊗ₜ[ℝ] b)) = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg x.ofConv hab
    have hp (x : WithConv (A →ₐ[ℂ] ℂ)) :
        x.ofConv (f (1 ⊗ₜ[ℝ] a)) = 0 ∧ x.ofConv (f (1 ⊗ₜ[ℝ] b)) = 0 := by
      obtain ⟨y, hy⟩ := h x
      apply complex_parts_eq_zero (hm x)
      rw [← hy, ← hy]
      exact hm y
    exact ⟨IsNilpotent.eq_zero (isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
      fun x => (hp (toConv x)).1), IsNilpotent.eq_zero (isNilpotent_of_forall_algHom_eq_zero
        (k := ℂ) fun x => (hp (toConv x)).2)⟩)
  have hh := isHopfIdeal_ker_bialgHom f
  rw [he] at hh
  exact ⟨_, (isHopfIdeal_extendIdeal_iff ℝ ℂ _).mp hh, he⟩

end AlgebraicGeometry.GroupScheme.RealForm

import AlgGroups.Foundations.IdentityComponent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Characters of finite-dimensional representations and nilpotence -/

open scoped TensorProduct nonZeroDivisors

universe u

namespace GenericFibre

open AlgebraicGeometry.GroupScheme

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B] {n : ℕ}

lemma pow_eq_zero {M : Matrix (Fin n) (Fin n) k} (h : IsNilpotent M) : M ^ n = 0 := by
  have he := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have hc := sub_eq_zero.mp he.eq_zero
  have hx := Matrix.aeval_self_charpoly M
  rwa [hc,map_pow,Polynomial.aeval_X,Fintype.card_fin] at hx

variable [IsAlgClosed k] [Algebra.FiniteType k B]

/-- A matrix coefficient of the nth power detects a character of a
commutative algebra where b stays nonzero. Conversely every such
character forces this power to be nonzero. -/
theorem character_iff_pow (ρ : B →ₐ[k] Matrix (Fin n) (Fin n) k) (b : B) :
    (∃ p : B →ₐ[k] k, RingHom.ker ρ.toRingHom ≤ RingHom.ker p.toRingHom ∧ p b ≠ 0) ↔ ρ b ^ n ≠ 0 := by
  constructor
  · rintro ⟨p,hp,hb⟩ h
    have hz : p (b^n) = 0 := hp (show ρ (b^n) = 0 by rwa [map_pow])
    rw [map_pow] at hz
    exact pow_ne_zero n hb hz
  · intro h
    let J := RingHom.ker ρ.toRingHom
    let q := Ideal.Quotient.mkₐ k J
    have : Algebra.FiniteType k (B ⧸ J) :=
      Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective k J)
    by_contra! ht
    have hn : IsNilpotent (q b) := by
      apply isNilpotent_of_forall_algHom_eq_zero (k := k)
      intro z
      apply ht (z.comp q)
      intro a ha
      change z (Ideal.Quotient.mk _ a) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ha,map_zero]
    obtain ⟨m,hm⟩ := hn
    rw [← map_pow] at hm
    have h0 : ρ (b^m) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mp hm
    rw [map_pow] at h0
    exact h (pow_eq_zero ⟨m,h0⟩)

lemma exists_character (ρ : B →ₐ[k] Matrix (Fin n) (Fin n) k) (hn : 0 < n) :
    ∃ p : B →ₐ[k] k, RingHom.ker ρ.toRingHom ≤ RingHom.ker p.toRingHom := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨p,hp,_⟩ := (character_iff_pow ρ 1).mpr (by rw [map_one,one_pow]; exact one_ne_zero)
  exact ⟨p,hp⟩

end GenericFibre

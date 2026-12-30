import AlgGroups.Foundations.Algebra.FibreLifting

/-! # An open neighbourhood lifting property on rational points

A dominant morphism of affine varieties admits an open set of
base points each with some lift where the map is open. We do
not require finite generation of the base ring over k, or a
reduced source. -/

open scoped TensorProduct nonZeroDivisors

universe u

namespace GenericFibre

open AlgebraicGeometry.GroupScheme

variable {k R B : Type u} [Field k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [IsAlgClosed k] [IsDomain R] [Algebra.FiniteType k B]

/-- Openness at a chosen point, in terms of basic open sets. -/
def OpenAt (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] (q : B →ₐ[k] k) : Prop :=
  ∀ b : B, q b ≠ 0 → ∃ a : R, q (algebraMap R B a) ≠ 0 ∧
    ∀ y : R →ₐ[k] k, y a ≠ 0 → ∃ z : B →ₐ[k] k,
      (∀ r, z (algebraMap R B r) = y r) ∧ z b ≠ 0

theorem open_lifts (hinj : Function.Injective (algebraMap R B)) :
    ∃ d : R, d ≠ 0 ∧ ∀ p : R →ₐ[k] k, p d ≠ 0 →
      ∃ q : B →ₐ[k] k, (∀ r, q (algebraMap R B r) = p r) ∧ OpenAt R q := by
  have : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType k R B
  obtain ⟨n,d,hn,hd,⟨φ⟩⟩ := matrix_model hinj
  refine ⟨d,hd,fun p hp => ?_⟩
  obtain ⟨q,hq⟩ := exists_character (fibre φ p hp) hn
  have he := restrict_eq φ p hp hq
  refine ⟨q,he,fun b hb => ?_⟩
  obtain ⟨a,ha,hl⟩ := lift_on_open φ p hp hq b hb
  exact ⟨a,by rwa [he],hl⟩

theorem exists_open_point (hinj : Function.Injective (algebraMap R B)) :
    ∃ q : B →ₐ[k] k, OpenAt R q := by
  obtain ⟨d,hd,hs⟩ := open_lifts (k := k) hinj
  obtain ⟨p,hp⟩ : ∃ p : B →ₐ[k] k, p (algebraMap R B d) ≠ 0 := by
    by_contra! ht
    obtain ⟨n,hn⟩ := isNilpotent_of_forall_algHom_eq_zero ht
    rw [← map_pow,← map_zero (algebraMap R B)] at hn
    exact pow_ne_zero n hd (hinj hn)
  obtain ⟨q,_,hq⟩ := hs (p.comp (IsScalarTower.toAlgHom k R B)) hp
  exact ⟨q,hq⟩

end GenericFibre

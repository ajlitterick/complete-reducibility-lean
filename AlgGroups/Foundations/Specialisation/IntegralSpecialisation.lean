import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.Algebra.Polynomial.Lifts

/-! # Extending a specialisation to an integral algebra -/

open Polynomial

universe u

namespace FrobeniusDescent

variable {F k A B : Type u} [Field F] [Field k] [Algebra F k] [CommRing A]
  [Algebra F A] [CommRing B] [Algebra F B] [Algebra A B] [IsScalarTower F A B]

variable [IsAlgClosed k] [Algebra.FiniteType F B]

/-- Lift a rational point across an injective integral map, taking
values in any algebraically closed extension. -/
theorem extend_integral [Algebra.IsIntegral A B] [FaithfulSMul A B]
    (f : A →ₐ[F] F) : ∃ g : B →ₐ[F] k, ∀ a : A,
      g (algebraMap A B a) = algebraMap F k (f a) := by
  let P := RingHom.ker f.toRingHom
  have hP : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a =>
    ⟨algebraMap F A a,f.commutes a⟩
  obtain ⟨Q,hq,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)]
        exact bot_le)
  let := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing F (B ⧸ Q)
  let g := (IsAlgClosed.lift (M := k) (R := F) (S := B ⧸ Q)).comp (Ideal.Quotient.mkₐ F Q)
  refine ⟨g,fun a => ?_⟩
  have ha : a - algebraMap F A (f a) ∈ P := by
    change f (a - algebraMap F A (f a)) = 0
    rw [map_sub,f.commutes,Algebra.algebraMap_self_apply,sub_self]
  rw [← he] at ha
  have hz : Ideal.Quotient.mk Q (algebraMap A B (a - algebraMap F A (f a))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hb : g (algebraMap A B (a - algebraMap F A (f a))) = 0 := by
    exact (congrArg (IsAlgClosed.lift (M := k) (R := F) (S := B ⧸ Q)) hz).trans (map_zero _)
  rw [map_sub,← IsScalarTower.algebraMap_apply,map_sub,g.commutes] at hb
  exact sub_eq_zero.mp hb

/-- Finite type nonempty schemes over perfect fields have separable
geometric points over the base field. -/
theorem perfect_point [PerfectField F] [Nontrivial B] :
    ∃ g : B →ₐ[F] k, ∀ b, IsSeparable F (g b) := by
  obtain ⟨Q,hq⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing F (B ⧸ Q)
  let e := IsAlgClosed.lift (M := k) (R := F) (S := B ⧸ Q)
  refine ⟨e.comp (Ideal.Quotient.mkₐ F Q),fun b => ?_⟩
  exact (Algebra.IsSeparable.isSeparable F (Ideal.Quotient.mk Q b)).map e e.injective

end FrobeniusDescent

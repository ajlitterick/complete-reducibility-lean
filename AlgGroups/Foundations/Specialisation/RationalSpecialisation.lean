import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-! # Specialising finitely many rational functions -/

open scoped nonZeroDivisors

universe u

namespace FrobeniusDescent

variable {F K R : Type u} [Field F] [Field K] [CommRing R] [IsDomain R]
  [Algebra F R] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]

/-- Any finitely generated F-subalgebra of a fraction field can
be evaluated over F if the domain has dense F-points. -/
theorem evaluate_fg (ht : ∀ d : R, d ≠ 0 → ∃ f : R →ₐ[F] F, f d ≠ 0)
    {D : Subalgebra F K} (hd : D.FG) : Nonempty (D →ₐ[F] F) := by
  obtain ⟨s,hs⟩ := hd
  obtain ⟨t,ht'⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    (fun x : s => x.val)
  let r := t.val
  have hr : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.property
  have hu : IsUnit (algebraMap R K r) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hr)
  let B := Localization.Away r
  let e : B →ₐ[R] K :=
    { toRingHom := IsLocalization.Away.lift r hu
      commutes' := IsLocalization.Away.lift_eq r hu }
  have hi : Function.Injective e := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers r) B e.toRingHom
    intro a ha
    change e (algebraMap R B a) = 0 at ha
    rw [e.commutes,IsFractionRing.to_map_eq_zero_iff] at ha
    rw [ha,map_zero]
  let h := e.restrictScalars F
  have hle : D ≤ h.range := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro a ha
    obtain ⟨v,hv⟩ := ht' ⟨a,ha⟩
    change algebraMap R K v = r • a at hv
    rw [Algebra.smul_def,mul_comm] at hv
    obtain ⟨u,he⟩ := IsLocalization.Away.algebraMap_isUnit (S := B) r
    refine ⟨algebraMap R B v * ↑u⁻¹,?_⟩
    change e _ = a
    apply hu.mul_left_inj.mp
    rw [← e.commutes r,← map_mul,← he,mul_assoc,Units.inv_mul,mul_one,e.commutes,hv,
      he,e.commutes]
  obtain ⟨f,hf⟩ := ht r hr
  have hfr := isUnit_iff_ne_zero.mpr hf
  let g : B →ₐ[F] F :=
    { toRingHom := IsLocalization.Away.lift r (g := f.toRingHom) hfr
      commutes' := fun x => by
        rw [IsScalarTower.algebraMap_apply F R B]
        exact (IsLocalization.Away.lift_eq (S := B) (g := f.toRingHom) r hfr _).trans
          (f.commutes x) }
  exact ⟨g.comp ((AlgEquiv.ofInjective h hi).symm.toAlgHom.comp (Subalgebra.inclusion hle))⟩

open scoped IntermediateField.algebraAdjoinAdjoin

theorem evaluate_transcendental [Infinite F] {L : Type u} [Field L] [Algebra F L]
    {S : Set L} (hs : AlgebraicIndependent F ((↑) : S → L))
    {D : Subalgebra F (IntermediateField.adjoin F S)} (hd : D.FG) :
    Nonempty (D →ₐ[F] F) := by
  let R := Algebra.adjoin F S
  let he : MvPolynomial S F ≃ₐ[F] R := by
    have h := hs.aevalEquiv
    rw [Subtype.range_coe] at h
    exact h
  refine evaluate_fg (R := R) (fun d hne => ?_) hd
  by_contra! h
  apply hne
  apply he.symm.injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro f
  rw [map_zero,← MvPolynomial.aeval_eq_eval]
  exact h ((MvPolynomial.aeval f).comp he.symm.toAlgHom)

end FrobeniusDescent

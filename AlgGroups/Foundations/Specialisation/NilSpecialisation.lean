import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.FieldTheory.SeparableClosure

/-! # Lifting separable points through nil ideals -/

universe u

namespace FrobeniusDescent

open Polynomial

variable {F R A k : Type u} [Field F] [CommRing R] [Algebra F R]
  [CommRing A] [Algebra F A] [Field k] [Algebra F k]

/-- For a finite type formally smooth quotient, a nil kernel
suffices. Restrict the domain to finitely many generator lifts. -/
theorem section_of_nil [Algebra.FiniteType F A] [Algebra.FormallySmooth F A]
    (f : R →ₐ[F] A) (hs : Function.Surjective f) (hn : ∀ x, f x = 0 → IsNilpotent x) :
    ∃ g : A →ₐ[F] R, ∀ x, f (g x) = x := by
  obtain ⟨s,hg⟩ := Algebra.FiniteType.out (R := F) (A := A)
  choose v hv using hs
  let t := v '' (s : Set A)
  let B := Algebra.adjoin F t
  have ht : Algebra.FiniteType F B := Algebra.FiniteType.adjoin_of_finite (s.finite_toSet.image v)
  have := Algebra.FiniteType.isNoetherianRing F B
  let e := f.comp B.val
  have he : Function.Surjective e := by
    rw [← AlgHom.range_eq_top,← hg]
    have eq : e.range = B.map f := by
      ext x
      exact ⟨fun ⟨y,hy⟩ => ⟨y,y.property,hy⟩,fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
    rw [eq,show B = Algebra.adjoin F t from rfl,f.map_adjoin]
    exact congrArg (Algebra.adjoin F) (by simp [t,Set.image_image,hv])
  have hj : IsNilpotent (RingHom.ker e.toRingHom) := by
    apply (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr
    intro x hx
    rw [mem_nilradical]
    obtain ⟨n,h⟩ := hn x hx
    exact ⟨n,Subtype.ext h⟩
  exact ⟨B.val.comp (Algebra.FormallySmooth.liftOfSurjective (AlgHom.id F A) e he hj),
    fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id F A) e he hj x⟩

/-- A separable point has a compatible lift across any surjection
with nil kernel, including thickenings of infinite embedding dimension. -/
theorem lift_separable [Algebra.FiniteType F A] (f : R →ₐ[F] k)
    (hs : Function.Surjective f) (hn : ∀ x, f x = 0 → IsNilpotent x)
    (g : A →ₐ[F] k) (hg : ∀ a, IsSeparable F (g a)) :
    ∃ h : A →ₐ[F] R, f.comp h = g := by
  have hi : Algebra.IsIntegral F g.range := by
    constructor
    rintro ⟨_,a,rfl⟩
    exact ⟨minpoly F (g a),minpoly.monic (hg a).isIntegral,
      Subtype.ext ((aeval_subalgebra_coe _ _ _).trans (minpoly.aeval _ _))⟩
  let := (isField_of_isIntegral_of_isField' (S := g.range) (Field.toIsField F)).toField
  have ht : Algebra.FiniteType F g.range := Algebra.FiniteType.of_surjective _
    g.rangeRestrict_surjective
  have hsep : Algebra.IsSeparable F g.range := by
    constructor
    rintro ⟨_,a,rfl⟩
    exact IsSeparable.of_algHom _ g.range.val (hg a)
  have := Algebra.FormallyEtale.of_isSeparable F g.range
  let B := g.range.comap f
  let e : B →ₐ[F] g.range := (f.comp B.val).codRestrict _ fun x => x.property
  have he : Function.Surjective e := by
    rintro ⟨a,ha⟩
    obtain ⟨x,rfl⟩ := hs a
    exact ⟨⟨x,ha⟩,rfl⟩
  have hj (x : B) (hx : e x = 0) : IsNilpotent x := by
    obtain ⟨n,h⟩ := hn x (congrArg Subtype.val hx)
    exact ⟨n,Subtype.ext h⟩
  obtain ⟨l,hl⟩ := section_of_nil e he hj
  exact ⟨B.val.comp (l.comp g.rangeRestrict),
    AlgHom.ext fun x => congrArg Subtype.val (hl (g.rangeRestrict x))⟩

end FrobeniusDescent

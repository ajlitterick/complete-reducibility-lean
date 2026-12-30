import Mathlib.RingTheory.Smooth.Locus

/-! # Smoothness from lifting local-algebra points

It suffices that the maps to the localisations at primes factor
through formally smooth algebras. A convenient sufficient condition
is the lifting of points through surjections onto local rings.
-/

universe u

namespace Algebra

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

theorem isSmoothAt_of_factors (p : Ideal A) [p.IsPrime] {S : Type u}
    [CommRing S] [Algebra R S] [FormallySmooth R S]
    (j : A →ₐ[R] S) (f : S →ₐ[R] Localization.AtPrime p)
    (h : ∀ a, f (j a) = algebraMap A (Localization.AtPrime p) a) : IsSmoothAt R p := by
  apply FormallySmooth.of_comp_surjective
  intro B _ _ I hI g
  obtain ⟨w,hw⟩ := FormallySmooth.comp_surjective R S I hI (g.comp f)
  have e (a : A) : Ideal.Quotient.mk I ((w.comp j) a) =
      g (algebraMap A (Localization.AtPrime p) a) := by
    rw [← h]
    exact AlgHom.congr_fun hw (j a)
  have hu (a : p.primeCompl) : IsUnit ((w.comp j) a) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp
    rw [e]
    exact (IsLocalization.map_units (Localization.AtPrime p) a).map g
  refine ⟨IsLocalization.liftAlgHom hu,IsLocalization.algHom_ext p.primeCompl ?_⟩
  ext a
  change Ideal.Quotient.mk I (IsLocalization.lift hu (algebraMap A (Localization.AtPrime p) a)) =
    g (algebraMap A (Localization.AtPrime p) a)
  rw [IsLocalization.lift_eq]
  exact e a

variable (R A) in
/-- No condition on the kernel of the surjection or locality of its source. -/
def LiftsLocalPoints : Prop :=
  ∀ {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [IsLocalRing T]
    (f : S →ₐ[R] T), Function.Surjective f → ∀ z : A →ₐ[R] T,
      ∃ w : A →ₐ[R] S, f.comp w = z

theorem LiftsLocalPoints.smoothAt (h : LiftsLocalPoints R A) (p : Ideal A) [p.IsPrime] :
    IsSmoothAt R p := by
  let T := Localization.AtPrime p
  let f : MvPolynomial T R →ₐ[R] T := MvPolynomial.aeval _root_.id
  have hf : Function.Surjective f := fun t =>
    ⟨MvPolynomial.X t,MvPolynomial.aeval_X (R := R) (_root_.id : T → T) t⟩
  obtain ⟨w,hw⟩ := h f hf (IsScalarTower.toAlgHom R A T)
  exact isSmoothAt_of_factors p w f (AlgHom.congr_fun hw)

theorem LiftsLocalPoints.smooth [FinitePresentation R A] (h : LiftsLocalPoints R A) :
    Smooth R A := by
  have : FormallySmooth R A := smoothLocus_eq_univ_iff.mp
    (Set.eq_univ_of_forall fun p => h.smoothAt p.asIdeal)
  exact ⟨inferInstance,inferInstance⟩

end Algebra

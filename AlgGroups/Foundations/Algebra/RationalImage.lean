import AlgGroups.Foundations.Algebra.TangentDensity
import AlgGroups.Foundations.Dimension

/-! # Rational points in the image of a family with all tangent directions -/

open AlgebraicGeometry WithConv Polynomial
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k R : Type u} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [IsDomain R]
  {κ : Type} [Fintype κ]

theorem rational_in_image (F : Type u) [Field F] [Algebra F k] [Infinite F]
    (a : κ → R) (d : κ → k) (h : ∀ x : κ → k, ∃ v : κ → k[X],
      (∀ i, (v i).coeff 0 = d i) ∧ (∀ i, (v i).coeff 1 = x i) ∧
      ∀ s : k, ∃ z : R →ₐ[k] k, ∀ i, (v i).eval s = z (a i))
    (r : R) (hr : r ≠ 0) :
    ∃ z : R →ₐ[k] k, z r ≠ 0 ∧ ∀ i, z (a i) ∈ Set.range (algebraMap F k) := by
  let f : MvPolynomial κ k →ₐ[k] R := MvPolynomial.aeval a
  have hi : Function.Injective f := by
    intro p q he
    apply sub_eq_zero.mp
    apply eq_zero_of_curves _ d
    intro x
    obtain ⟨v,hv,hx,hz⟩ := h x
    refine ⟨v,hv,hx,fun s => ?_⟩
    obtain ⟨z,hs⟩ := hz s
    have h' : MvPolynomial.aeval (fun i => (v i).eval s) = z.comp f := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X,AlgHom.comp_apply,hs]
      simp only [f,MvPolynomial.aeval_X]
    rw [h',map_sub,AlgHom.comp_apply,AlgHom.comp_apply,he,sub_self]
  let R' := Localization.Away r
  have : IsDomain R' := IsLocalization.isDomain_of_le_nonZeroDivisors R'
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hr))
  have : Algebra.FiniteType k R' :=
    Algebra.FiniteType.trans (R := k) (S := R) (A := R') inferInstance inferInstance
  let j := IsScalarTower.toAlgHom k R R'
  have hj : Function.Injective j := IsLocalization.injective R'
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hr))
  obtain ⟨b,hb,ho⟩ := exists_basicOpen_subset_range_algHom (j.comp f) (hj.comp hi)
  obtain ⟨x,hx,hne⟩ : ∃ x : κ → k, (∀ i, x i ∈ Set.range (algebraMap F k)) ∧
      MvPolynomial.aeval x b ≠ 0 := by
    by_contra! hn
    apply hb
    apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap F k))
      (fun _ => Set.infinite_range_of_injective (algebraMap F k).injective)
    intro x hx
    rw [map_zero (MvPolynomial.eval x)]
    exact hn x (fun i => hx i trivial)
  obtain ⟨z,hz⟩ := ho (MvPolynomial.aeval x) hne
  refine ⟨z.comp j,((IsLocalization.Away.algebraMap_isUnit (S := R') r).map z).ne_zero,fun i => ?_⟩
  have h' := AlgHom.congr_fun hz (MvPolynomial.X i)
  simp only [AlgHom.comp_apply,f,MvPolynomial.aeval_X] at h'
  rw [AlgHom.comp_apply,h']
  exact hx i

end AlgebraicGeometry.GroupScheme.StableTorus

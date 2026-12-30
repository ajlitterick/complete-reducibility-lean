import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.MinimalLimits
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.Conjugacy
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LimitOn

/-! # A single minimal limit detects relative complete reducibility

The image, as a subgroup, only has to be conjugate to H. For the
other implication the conjugator works pointwise on the entire H
and may be chosen unipotent.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Ring

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

theorem leviImage_eq_conj (hh : H ≤ dynamicParabolic R A c)
    {g : Points (Spec[R] A) (baseSpec R)}
    (hl : ∀ x, ∀ hx : x ∈ H, limitMap R A c ⟨x, hh hx⟩ = g * x * g⁻¹) :
    leviImage c H = conjSubgroup g H := by
  ext z
  rw [mem_leviImage_iff hh]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hl x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hl x hx⟩

end Ring

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem IsRelativelyGCompletelyReducibleOver.limit_conjugate
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (h : IsRelativelyGCompletelyReducibleOver F K H)
    (hc : RationalIn F K c) (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    ∃ g ∈ rationalPointsIn (A₀ := A₀) F K, g ∈ dynamicUnipotent k (k ⊗[F] A₀) c ∧
      ∀ x, ∀ hx : x ∈ H, limitMap k (k ⊗[F] A₀) c ⟨x, hh hx⟩ = g * x * g⁻¹ := by
  obtain ⟨u, hu, hk, hv, hl⟩ := (h.criterion hG _ ⟨c, hc, rfl⟩ hh).exists_conjugator hG hc
  refine ⟨u⁻¹, ⟨(rationalPoints F k A₀).inv_mem hu, (K.pointsSubgroup _).inv_mem hk⟩, inv_mem hv, fun x hx => ?_⟩
  rw [inv_inv]
  exact limitMap_eq_conj_of_mem_conj_levi c _ hv (hl x hx)

theorem IsRelativelyGCompletelyReducibleOver.image_conjugate
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (h : IsRelativelyGCompletelyReducibleOver F K H)
    (hc : RationalIn F K c) (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    ∃ g ∈ rationalPointsIn (A₀ := A₀) F K, g ∈ dynamicUnipotent k (k ⊗[F] A₀) c ∧
      leviImage c H = conjSubgroup g H := by
  obtain ⟨g, hg, hu, hl⟩ := h.limit_conjugate hG hc hh
  exact ⟨g, hg, hu, leviImage_eq_conj hh hl⟩

variable (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : K.IsReductive k)
  (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))

include hG hK hf

theorem relativeCR_over_iff_conjugate_minimal_image (hc : RationalIn F K c)
    (hm : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c)) :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      ∃ g ∈ rationalPointsIn (A₀ := A₀) F K, leviImage c H = conjSubgroup g H := by
  constructor
  · intro h
    obtain ⟨g, hg, -, he⟩ := h.image_conjugate hG hc hm.prop.2
    exact ⟨g, hg, he⟩
  · rintro ⟨g, hg, he⟩
    apply (relativeCR_over_conj_iff hG hf hg.1 hg.2).mp
    rw [← he]
    exact hm.leviImage_CR hG hK hf hc

/-- No labels on the elements of the limiting subgroup are needed. -/
theorem relativeCR_over_iff_conjugate_images :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      ∀ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c → H ≤ dynamicParabolic k (k ⊗[F] A₀) c →
        ∃ g ∈ rationalPointsIn (A₀ := A₀) F K, leviImage c H = conjSubgroup g H := by
  constructor
  · intro h c hc hh
    obtain ⟨g, hg, -, he⟩ := h.image_conjugate hG hc hh
    exact ⟨g, hg, he⟩
  · intro h
    obtain ⟨c, hc, hm, -⟩ := exists_rational_semisimplification hG hK hf H
    exact (relativeCR_over_iff_conjugate_minimal_image hG hK hf hc hm).mpr (h c hc hm.prop.2)

end AlgebraicGeometry.GroupScheme

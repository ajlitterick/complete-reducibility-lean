import Papers.OnRelativeCompleteReducibility.Rationality.Theorems

/-! # A full Levi over the ground field

Show directly that the actual quotient presentation of a full Levi
reflects Definition 5.1 irreducibility, even in the disconnected case.
This cannot use the disputed irreducibility equivalence.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem definedOver_top [IsAlgClosed k] [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)] :
    IsDefinedOver F (⊤ : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) := by
  have h : RationalCochar F (trivialCocharacter k (Spec[k] (k ⊗[F] A₀))) :=
    (rationalIn_trivial (F := F) (K := ClosedSubgroupScheme.top _)).1
  rw [← dynamicParabolic_trivial k (k ⊗[F] A₀)]
  exact h.parabolic

variable [IsAlgClosed k]

theorem irreducible_of_full_levi_quotient (I : Ideal A₀) [I.IsHopfIdeal F]
    (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I)
    (ht : dynamicLevi k (k ⊗[F] A₀) c = ⊤)
    (hi : IsRelativelyGIrreducibleOver (k := k) (A₀ := A₀ ⧸ I) F
      (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I)))) :
    IsRelativelyGIrreducibleOver F K H := by
  have hr := (affinePoints_range_of_leviIdeal I he).trans ht
  rintro _ ⟨a, rfl⟩ hp hh
  have ha : CocharFactorsThrough (extendIdeal F k I) (K.cocharacter k a) := by
    rw [← he, cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [killsIdeal_levi_iff_mem, ht]
    exact Subgroup.mem_top _
  obtain ⟨z, hz⟩ := exists_cocharPush_of_ker (scalarQuotient F k I) (scalarQuotient_surjective F k I)
    (scalarQuotient_ker F k I) ha
  have hK : z.hom ∈ (K.preimage (scalarQuotient F k I)).pointsSubgroup (Gm k) := by
    rw [K.preimage_cocharacter_iff, hz]
    exact (K.exists_cocharacter_iff_hom_mem _).mp ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := ((K.preimage (scalarQuotient F k I)).exists_cocharacter_iff_hom_mem z).mpr hK
  have hq := comap_affinePoints_parabolic (scalarQuotient F k I) (scalarQuotient_surjective F k I) z
  rw [hz] at hq
  have hq' := hi _ ⟨b, hq.trans (congrArg (dynamicParabolic k (k ⊗[F] (A₀ ⧸ I))) hb.symm)⟩
    (hp.comap_scalarQuotient I (by rw [hr]; exact le_top))
    (Subgroup.comap_mono hh)
  have hle := Subgroup.map_le_iff_le_comap.mpr hq'.ge
  rw [Subgroup.map_top, hr] at hle
  exact top_unique hle

theorem IsRelativelyIrreducibleInLeviOver.of_top
    {c₀ : Cocharacter F (Spec[F] A₀)} (hi : IsRelativelyIrreducibleInLeviOver F K H c₀)
    (ht : dynamicLevi k (k ⊗[F] A₀) (cocharExt k c₀) = ⊤) : IsRelativelyGIrreducibleOver F K H :=
  irreducible_of_full_levi_quotient (dynamicLeviIdeal F A₀ c₀)
    (dynamicLeviIdeal_cocharExt k c₀) ht hi

end AlgebraicGeometry.GroupScheme

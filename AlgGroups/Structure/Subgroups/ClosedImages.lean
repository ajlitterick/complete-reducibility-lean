import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # Closedness under images and preimages of group morphisms

Closedness under inverse and direct images of group morphisms.
-/
open AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B]

/-- Pull back equations defining the closed subgroup. -/
theorem IsZariskiClosedPoints.comap_morphism {H : Subgroup (WithConv (B →ₐ[k] k))}
    (h : IsZariskiClosedPoints H) (f : B →ₐc[k] A) :
    IsZariskiClosedPoints (H.comap (kPointsPullHom f)) := by
  intro x hx
  apply h (kPointsPullHom f x)
  intro b hb
  exact hx (f b) ((mem_vanishingIdeal_iff _ _ _ _).mpr fun y hy =>
    (mem_vanishingIdeal_iff _ _ _ _).mp hb (kPointsPullHom f y) hy)

variable [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- Closedness of a subgroup image on geometric points. -/
theorem IsZariskiClosedPoints.map_morphism {H : Subgroup (Pt A)}
    (h : IsZariskiClosedPoints H) (f : B →ₐc[k] A) :
    IsZariskiClosedPoints (H.map (pull f)) := by
  let I := vanishingIdeal k A H
  let p := (mkH I).comp f
  intro x hx
  have hk : KillsIdeal k B (RingHom.ker p.toAlgHom.toRingHom) x := by
    intro a ha
    refine hx a ((mem_vanishingIdeal_iff k B _ a).mpr ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact (mem_vanishingIdeal_iff k A H _).mp (Ideal.Quotient.eq_zero_iff_mem.mp ha : f a ∈ I) y hy
  obtain ⟨z,hz⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker p hk
  exact ⟨_,h _ (killsIdeal_kPointsPullHom_mk I z),hz⟩

end AlgebraicGeometry.GroupScheme

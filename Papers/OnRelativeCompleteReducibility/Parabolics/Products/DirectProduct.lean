import Papers.OnRelativeCompleteReducibility.Parabolics.Products.ProductFactors

/-! # Corollary 4.7 over a commutative ring -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {p q : Spec[R] A ⟶ Spec[R] A} [IsMonHom p] [IsMonHom q]
  {K L M : ClosedSubgroupScheme (Spec[R] A)}
  {H : Subgroup (Points (Spec[R] A) (baseSpec R))}

namespace ProductProjections

variable (h : ProductProjections p q)
include h

lemma relativeCR_factor (hl : ProjectsTo p K L)
    (hr : IsRelativelyGCompletelyReducible R A K H) :
    IsRelativelyGCompletelyReducible R A L H := by
  intro a ha
  obtain ⟨c, hc⟩ := hl.ambient a
  obtain ⟨d, hd, hh⟩ := hr c (hc.symm ▸ ha)
  obtain ⟨b, hb⟩ := hl.cocharacter d
  rw [hc] at hd
  refine ⟨b, ?_, ?_⟩
  · rw [hb]
    ext x
    rw [h.mem_projected, ← hd, ← h.mem_projected, hl.map_fixed]
  · rw [hb]
    rw [h.levi_eq_inf] at hh
    exact hh.trans inf_le_left

/-- An internal formulation of Corollary 4.7. No smoothness, affine
finite type, reductivity or field hypothesis is required. -/
theorem corollary_4_7 (hl : ProjectsTo p K L) (hm : ProjectsTo q K M) :
    IsRelativelyGCompletelyReducible R A K H ↔
      IsRelativelyGCompletelyReducible R A L H ∧ IsRelativelyGCompletelyReducible R A M H := by
  refine ⟨fun hr => ⟨h.relativeCR_factor hl hr, h.symm.relativeCR_factor hm hr⟩, ?_⟩
  rintro ⟨hr, hs⟩ c hc
  obtain ⟨a, ha⟩ := hl.cocharacter c
  obtain ⟨b, hb⟩ := hm.cocharacter c
  rw [h.parabolic_eq_inf, ← ha, ← hb, le_inf_iff] at hc
  obtain ⟨a', ha', hL⟩ := hr a hc.1
  obtain ⟨b', hb', hM⟩ := hs b hc.2
  obtain ⟨d, hd, he⟩ := h.assemble hl hm a' b'
  refine ⟨d, ?_, ?_⟩
  · rw [h.parabolic_eq_inf, h.parabolic_eq_inf (K.cocharacter R d), hd, he, ← ha', ← hb', ha, hb]
  · rw [h.levi_eq_inf, hd, he]
    exact le_inf hL hM

end ProductProjections
end AlgebraicGeometry.GroupScheme

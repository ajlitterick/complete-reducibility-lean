import AlgGroups.Structure.Borel.BorelUnipotent
import AlgGroups.Structure.Dynamic.RParabolic

/-! # Borels as the minimal parabolics on geometric points -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A]
  [HopfAlgebra k A] [IsDomain A]

theorem dynamicParabolic_anti_iff [Algebra.FiniteType k A]
    (c d : Cocharacter k (Spec[k] A)) :
    dynamicParabolic k A c ≤ dynamicParabolic k A d ↔
      dynamicParabolicIdeal k A d ≤ dynamicParabolicIdeal k A c := by
  have := isDomain_dynamicParabolic c
  constructor
  · exact fun h => le_of_forall_killsIdeal (k := k) _ _ fun x hx =>
      (killsIdeal_parabolic_iff_mem d x).mpr (h ((killsIdeal_parabolic_iff_mem c x).mp hx))
  · intro h x hx
    obtain ⟨g,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    rw [← killsIdeal_parabolic_iff_mem] at hx ⊢
    exact fun a ha => hx a (h ha)

theorem borel_iff_minimal_parabolic (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) :
    IsBorelIdeal k A (dynamicParabolicIdeal k A c) ↔
      Minimal (IsRParabolic k A) (dynamicParabolic k A c) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro hc
    refine ⟨⟨c,rfl⟩,?_⟩
    rintro _ ⟨d,rfl⟩ hdc
    obtain ⟨B,hB,hB'⟩ := exists_isBorelIdeal_dynamicParabolicIdeal_le hG d
    have := hc.1
    have := hc.2.1
    have he := hB.2.2.2 _ hc.2.2.1 (((dynamicParabolic_anti_iff _ _).mp hdc).trans hB')
    exact (dynamicParabolic_anti_iff _ _).mpr (he.symm ▸ hB')
  · intro h
    obtain ⟨B,hB,hB'⟩ := exists_isBorelIdeal_dynamicParabolicIdeal_le hG c
    obtain ⟨d,rfl⟩ := hB.exists_dynamicParabolicIdeal hG
    have hcd := h.2 ⟨d,rfl⟩ ((dynamicParabolic_anti_iff _ _).mpr hB')
    rwa [le_antisymm hB' ((dynamicParabolic_anti_iff _ _).mp hcd)]

end AlgebraicGeometry.GroupScheme

import AlgGroups.Structure.Rationality.GaloisConjugation
import CompleteReducibility.Relative.Descent.Witness

/-! # Proper destabilisation is Galois stable -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Geometric

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The parabolic of c contains H but admits no relative Levi containing H. -/
def ProperTest (K : ClosedSubgroupScheme (Spec[k] A))
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) (c : Cocharacter k (Spec[k] A)) : Prop :=
  H ≤ dynamicParabolic k A c ∧ ¬ HasRelativeLeviContaining k A K (dynamicParabolic k A c) H

end Geometric

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [IsAlgClosed k]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
  {c d : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)

open WeightFiltration

theorem twistCochar_mem (γ : k ≃ₐ[F] k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hc : c.hom ∈ K.pointsSubgroup (Gm k)) :
    (twistCochar γ c).hom ∈ K.pointsSubgroup (Gm k) :=
  (cochar_mem_iff_eval K _).mpr (mem_conjugate hf ((cochar_mem_iff_eval K c).mp hc)
    (twistCochar_proj γ c))

theorem twist_levi (γ : k ≃ₐ[F] k) (hf : IsDefinedOver F H)
    (hc : H ≤ dynamicLevi k Gr c) : H ≤ dynamicLevi k Gr (twistCochar γ c) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective x
  obtain ⟨z,rfl⟩ : ∃ z : Pt, twist γ z = y := by
    exact ⟨twist γ⁻¹ y, by rw [twist_mul,mul_inv_cancel,twist_one]⟩
  have hz := twist_mem γ⁻¹ hf (x := twist γ z) hx
  rw [twist_mul, inv_mul_cancel, twist_one] at hz
  have hl := (killsIdeal_dynamicLeviIdeal_iff_commute c z).mp
    ((killsIdeal_levi_iff_mem c z).mpr (hc hz))
  rw [← killsIdeal_levi_iff_mem, killsIdeal_dynamicLeviIdeal_iff_commute]
  intro t
  obtain ⟨u,rfl⟩ := twist_units_surj γ t
  rw [← twist_eval, ← map_mul, ← map_mul, hl]

variable [_root_.IsReduced (k ⊗[F] A)] [Algebra.FiniteType F A]

theorem twist_par (γ : k ≃ₐ[F] k) (hf : IsDefinedOver F H)
    (hc : H ≤ dynamicParabolic k Gr c) :
    H ≤ dynamicParabolic k Gr (twistCochar γ c) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective x
  obtain ⟨z,rfl⟩ : ∃ z : Pt, twist γ z = y := by
    exact ⟨twist γ⁻¹ y, by rw [twist_mul,mul_inv_cancel,twist_one]⟩
  have hz := twist_mem γ⁻¹ hf (x := twist γ z) hx
  rw [twist_mul, inv_mul_cancel, twist_one] at hz
  exact (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mpr
    (twist_mem_par γ c ((mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp (hc hz)))

theorem twist_par_le (γ : k ≃ₐ[F] k)
    (h : dynamicParabolic k Gr c ≤ dynamicParabolic k Gr d) :
    dynamicParabolic k Gr (twistCochar γ c) ≤ dynamicParabolic k Gr (twistCochar γ d) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective x
  have hy := twist_mem_par γ⁻¹ _ ((mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp hx)
  rw [twistCochar_mul, inv_mul_cancel, twistCochar_one] at hy
  have hz := twist_mem_par γ d ((mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp
    (h ((mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mpr hy)))
  rw [twist_mul,mul_inv_cancel,twist_one] at hz
  exact (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mpr hz

theorem twist_proper (γ : k ≃ₐ[F] k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hh : IsDefinedOver F H) (hc : ProperTest K H c) :
    ProperTest K H (twistCochar γ c) := by
  refine ⟨twist_par γ hh hc.1, ?_⟩
  rintro ⟨a, hp, hl⟩
  obtain ⟨b,hb⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr (twistCochar_mem γ⁻¹ hf
    ((K.exists_cocharacter_iff_hom_mem _).mp ⟨a,rfl⟩))
  apply hc.2
  refine ⟨b, ?_, by rw [hb]; exact twist_levi γ⁻¹ hh hl⟩
  have he := le_antisymm (twist_par_le γ⁻¹ hp.le) (twist_par_le γ⁻¹ hp.ge)
  rw [twistCochar_mul, inv_mul_cancel, twistCochar_one, ← hb] at he
  exact he

end AlgebraicGeometry.GroupScheme

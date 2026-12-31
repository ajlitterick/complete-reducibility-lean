import AlgGroups.Structure.CentreQuotient.Weyl
import AlgGroups.Structure.Lie.Separability.InnerAction
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.Monomial

/-! # The normaliser of the diagonal torus in PGL₂

Work in any presentation of PGL₂ by the quotient of GL₂ by its centre.
The transposition gives an involution outside the torus, acting by
inversion. The normaliser has precisely the two indicated cosets. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [IsDomain B]
local notation "A" => GLHopf k (Fin 2)
local notation "D" => glTorusIdeal k 2
local notation "T" => killSubgroup (k := k) D

variable {q : B →ₐc[k] GLHopf k (Fin 2)} (hq : IsCentreQuotient q)
local notation "I" => pushIdeal (k := k) (B := B) q D
local notation "T'" => killSubgroup (k := k) I
local notation "N" => normaliserPoints k I
local notation "π" => kPointsPullHom (k := k) q
local notation "s" => π (swap k)

include hq

theorem torus_ne_bot : T' ≠ ⊥ := by
  obtain ⟨t,ht⟩ := exists_unit_ne_one k
  intro he
  have h : π (diag t) ∈ T' := by
    rw [hq.killSubgroup_pushIdeal_eq_map (glHopf_isReductive k 2) D (isMaxTorusIdeal_glTorus k 2)]
    exact ⟨_,diag_mem t,rfl⟩
  rw [he,mem_bot,hq.kPointsPullHom_eq_one_iff] at h
  exact diag_noncentral ht h

theorem swap_not_mem : s ∉ T' := by
  rw [mem_killSubgroup_iff,hq.killsIdeal_pushIdeal_kPointsPullHom_iff_torus
    (glHopf_isReductive k 2) D (isMaxTorusIdeal_glTorus k 2),← mem_killSubgroup_iff,mem_torus]
  simp [swap_val]

theorem normaliser_eq_map : N = (normaliserPoints k D).map π := by
  ext y
  obtain ⟨x,rfl⟩ := hq.surjective_kPoints y
  have h := hq.kPointsPullHom_mem_normaliserPoints_iff D (glHopf_isReductive k 2)
    (isMaxTorusIdeal_glTorus k 2)
  refine ⟨fun hx => ⟨x,(h x).mp hx,rfl⟩, ?_⟩
  rintro ⟨z,hz,hzx⟩
  exact hzx ▸ (h z).mpr hz

theorem swap_mem : s ∈ N := by
  rw [normaliser_eq_map hq]
  exact ⟨_,by rw [normaliser_points_eq]; exact swap_normalises,rfl⟩

theorem inverts {x} (hx : x ∈ T') : s * x * s ⁻¹ = x⁻¹ := by
  rw [hq.killSubgroup_pushIdeal_eq_map (glHopf_isReductive k 2) D
    (isMaxTorusIdeal_glTorus k 2)] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have h := (hq.kPointsPullHom_eq_one_iff _).mpr (swap_inverts hy)
  simp only [map_mul,map_inv] at h
  exact eq_inv_of_mul_eq_one_left h

theorem two_cosets {x} (hx : x ∈ N) : x ∈ T' ∨ x * s ∈ T' := by
  rw [normaliser_eq_map hq,normaliser_points_eq] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [hq.killSubgroup_pushIdeal_eq_map (glHopf_isReductive k 2) D
    (isMaxTorusIdeal_glTorus k 2)]
  rcases monomial hy with ht|ht
  · exact .inl ⟨_,ht,rfl⟩
  · exact .inr ⟨_,ht,map_mul _ _ _⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

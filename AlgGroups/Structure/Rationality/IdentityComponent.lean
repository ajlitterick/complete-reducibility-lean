import AlgGroups.Foundations.Algebra.ClopenDescent
import AlgGroups.Structure.Rationality.GaloisConjugation
import AlgGroups.Structure.Rationality.ScalarExtension
import AlgGroups.Structure.Rationality.SeparableDescent

/-! # Field of definition of the geometric identity component -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

private theorem map_selector {R D : Type u} [CommRing R] [CommRing D]
    (I J : Ideal R) (f : R →+* D) (hs : Function.Surjective f)
    (h : ∃ e ∈ J, ∀ x ∈ J, x - e*x ∈ I) :
    ∃ e ∈ J.map f, ∀ x ∈ J.map f, x - e*x ∈ I.map f := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨f e,Ideal.mem_map_of_mem _ he,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).mp hx
  rw [← map_mul, ← map_sub]
  exact Ideal.mem_map_of_mem _ (h _ hy)

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [IsAlgClosed k] [Algebra.IsAlgebraic F k]
  [Algebra.FiniteType F A]
  (I : Ideal (k ⊗[F] A)) [I.IsHopfIdeal k] [_root_.IsReduced ((k ⊗[F] A) ⧸ I)]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)
local notation:max "V" J:max => killSubgroup (k := k) J
local notation "J₀" => Ideal.comap (Ideal.Quotient.mk I) (identityComponentIdeal k (Gr ⧸ I))
local notation "K₀" => ClosedSubgroupScheme.ofHopfIdeal k Gr I

theorem defined_component_ideal
    (hf : IsDefinedOver F ((K₀).pointsSubgroup (baseSpec k))) :
    ∃ L : Ideal A, J₀ = L.map (Algebra.TensorProduct.includeRight : A →ₐ[F] Gr) := by
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) I (identityComponentIdeal k (Gr ⧸ I))
  have : _root_.IsReduced (Gr ⧸ J₀) :=
    isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  apply descend_separable_ideal
  · intro γ a ha
    rw [← vanishingIdeal_killSubgroup (k := k) J₀]
    intro x hx
    have ht := twist_semi γ (twist γ⁻¹ x) a
    rw [twist_mul,mul_inv_cancel,twist_one,
      (mem_killSubgroup_iff _ _).mp (twist_component I hf γ⁻¹ x hx) a ha,map_zero] at ht
    exact ht
  · let φ := (towerEquiv F Sep k A).toAlgEquiv.toAlgHom.toRingHom
    have hs := map_selector I J₀ φ (towerEquiv F Sep k A).surjective (component_selector I)
    have hi : I ≤ J₀ := by
      intro a ha
      change Ideal.Quotient.mk I a ∈ identityComponentIdeal k (Gr ⧸ I)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Ideal.zero_mem _
    obtain ⟨L,hL⟩ := (defined_in_tower Sep hf).2
    rw [transfer_vanishing,algPoints_ofHopf,vanishingIdeal_killSubgroup] at hL
    exact descend_clopen (F := Sep) (k := k) (D := Sep ⊗[F] A)
      (I.map φ) ((J₀).map φ) ⟨L,hL⟩ (Ideal.map_mono hi) hs

end AlgebraicGeometry.GroupScheme

import AlgGroups.Structure.Isogeny.RationalLift
import AlgGroups.Structure.Rationality.FiltrationOrbit

/-! # Galois stability of the connected derived subgroup

For a group K defined over the ground field, the identity component
and its derived subgroup are stable under automorphisms of the
algebraic closure over that field.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A]
local notation "Gₖ" => (k ⊗[F] A)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I

theorem twist_semi (γ : k ≃ₐ[F] k) (x : Pt Gₖ) (a : Gₖ) :
    (twist γ x).ofConv (semi γ a) = γ (x.ofConv a) := by
  have he : twist γ x = twPoint γ x := by
    apply (extPts F k A k).injective
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    rw [extPts_apply, extPts_apply, twist_apply, twPoint_one_tmul]
  rw [he, twPoint_semi]

theorem twist_identity [IsAlgClosed k] [Algebra.FiniteType F A]
    (γ : k ≃ₐ[F] k) (x : Pt Gₖ) (hx : x ∈ V (identityComponentIdeal k Gₖ)) :
    twist γ x ∈ V (identityComponentIdeal k Gₖ) := by
  let I := identityComponentIdeal k Gₖ
  let P := I.comap (semi γ⁻¹).toRingHom
  have : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal Gₖ) ≤ P)
  have he : Q = I := by
    apply eq_identityComponentIdeal_of_mem_minimalPrimes k Gₖ hQ
    intro y hy
    have hz := killsIdeal_one (k := k) I (semi γ⁻¹ y) (hQP hy)
    change Coalgebra.counit (R := k) (semi γ⁻¹ y) = 0 at hz
    rwa [counit_semi, map_eq_zero_iff _ (γ⁻¹).injective] at hz
  rw [he] at hQP
  apply (mem_killSubgroup_iff _ _).mpr
  intro a ha
  rw [← semi_inv γ a, twist_semi, (mem_killSubgroup_iff _ _).mp hx (semi γ⁻¹ a) (hQP ha),
    map_zero]

variable [IsAlgClosed k] [Algebra.FiniteType F A]
  (K : Ideal (k ⊗[F] A)) [K.IsHopfIdeal k] [_root_.IsReduced ((k ⊗[F] A) ⧸ K)]
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (Gₖ ⧸ K))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k Gₖ K

omit [IsAlgClosed k] [Algebra.FiniteType F A] [_root_.IsReduced (Gₖ ⧸ K)] in
theorem algPoints_ofHopf :
    algPoints (A := Gₖ) ((Kₛ).pointsSubgroup (baseSpec k)) = V K := by
  ext x
  exact (mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff k Gₖ K k x).trans
    (mem_killSubgroup_iff K x).symm

variable [(Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k ((k ⊗[F] A) ⧸ K))).IsHopfIdeal k]

theorem twist_component (hf : IsDefinedOver (k := k) (A₀ := A) F ((Kₛ).pointsSubgroup (baseSpec k)))
    (γ : k ≃ₐ[F] k) (x : Pt Gₖ) (hx : x ∈ V I₀) :
    twist γ x ∈ V I₀ := by
  obtain ⟨J,hJ⟩ := hf.2
  rw [algPoints_ofHopf K, vanishingIdeal_killSubgroup] at hJ
  let P := (I₀).comap (semi γ⁻¹).toRingHom
  have : (I₀).IsPrime := Ideal.comap_isPrime _ _
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hp : I₀ ≤ P := by
    apply comap_identityComponentIdeal_le K
    · rw [hJ]
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change Ideal.Quotient.mk K (semi γ⁻¹ (1 ⊗ₜ[F] a)) ∈ identityComponentIdeal k (Gₖ ⧸ K)
      have h : (1 : k) ⊗ₜ[F] a ∈ K := by
        rw [hJ]
        exact Ideal.mem_map_of_mem _ ha
      rw [semi_tmul, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr h]
      exact Ideal.zero_mem _
    · intro a ha
      change Coalgebra.counit (R := k) a = 0
      have hz := killsIdeal_one (k := k) (identityComponentIdeal k (Gₖ ⧸ K))
        (Ideal.Quotient.mk K (semi γ⁻¹ a)) ha
      change Coalgebra.counit (R := k) (Ideal.Quotient.mk K (semi γ⁻¹ a)) = 0 at hz
      rwa [Bialgebra.Quotient.counit_mk, counit_semi, map_eq_zero_iff _ (γ⁻¹).injective] at hz
  apply (mem_killSubgroup_iff _ _).mpr
  intro a ha
  rw [← semi_inv γ a, twist_semi, (mem_killSubgroup_iff _ _).mp hx (semi γ⁻¹ a) (hp ha), map_zero]

theorem twist_derived (hf : IsDefinedOver (k := k) (A₀ := A) F ((Kₛ).pointsSubgroup (baseSpec k)))
    (γ : k ≃ₐ[F] k) (x : Pt Gₖ) (hx : x ∈ ⁅V I₀, V I₀⁆) :
    twist γ x ∈ ⁅V I₀, V I₀⁆ := by
  have h : (V I₀).map (twist γ) ≤ V I₀ := Subgroup.map_le_iff_le_comap.mpr
    (fun _ hy => twist_component K hf γ _ hy)
  have hd : (⁅V I₀, V I₀⁆ : Subgroup (Pt Gₖ)).map (twist γ) ≤ ⁅V I₀, V I₀⁆ := by
    rw [Subgroup.map_commutator]
    exact commutator_mono h h
  exact hd ⟨x,hx,rfl⟩

end AlgebraicGeometry.GroupScheme

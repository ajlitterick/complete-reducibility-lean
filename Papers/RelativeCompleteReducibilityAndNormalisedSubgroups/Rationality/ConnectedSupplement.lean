import AlgGroups.Structure.Rationality.DerivedSubgroup
import AlgGroups.Structure.Rationality.IdentityComponent
import AlgGroups.Structure.Subgroups.ReductiveSupplement

/-! # The connected assertion in Lemma 7.1 over an arbitrary field -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [IsAlgClosed k] [Algebra.IsAlgebraic F k]
  [Algebra.FiniteType F A]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" D:max => WithConv (D →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max =>
  kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

omit [Algebra.IsAlgebraic F k] in
theorem defined_derived (J : Ideal Gr) [J.IsHopfIdeal k] [_root_.IsReduced (Gr ⧸ J)]
    (hj : ∃ L : Ideal A, J = extendIdeal F k L) :
    ∃ L : Ideal A, vanishingIdeal k Gr ⁅V J,V J⁆ = extendIdeal F k L := by
  let S := (ClosedSubgroupScheme.ofHopfIdeal k Gr J).pointsSubgroup (baseSpec k)
  have hs : algPoints (A := Gr) S = V J := algPoints_ofHopf J
  have h : IsDefinedOver F S := by
    constructor
    · rw [hs]
      intro x hx
      rw [vanishingIdeal_killSubgroup] at hx
      exact (mem_killSubgroup_iff J _).mpr hx
    · rw [hs, vanishingIdeal_killSubgroup]
      exact hj
  let e := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k))
  have he : (V J).map e.toMonoidHom = S := by
    rw [← hs]
    exact map_comap_eq_self_of_surjective e.surjective _
  have hc : algPoints (A := Gr) ⁅S,S⁆ = ⁅V J,V J⁆ := by
    rw [← he, ← Subgroup.map_commutator]
    exact comap_map_eq_self_of_injective e.injective _
  rw [← hc]
  exact defined_commutator_ideal h

variable (K : Ideal (k ⊗[F] A)) [K.IsHopfIdeal k]
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (Gr ⧸ K))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k Gr K

/-- Over any field one can take the reduced geometric supplement with
its identity component defined over the ground field. All cocharacters
of the supplement factor through this component. -/
theorem lemma_7_1_identity
    (hk : IsReductive k (Spec[k] (Gr ⧸ K)))
    (hf : IsDefinedOver F ((Kₛ).pointsSubgroup (baseSpec k))) :
    let N := normaliserPoints k I₀
    let C := centraliserPoints k I₀
    let X := (V (identityComponentIdeal k (Gr ⧸ K))).map (inc K)
    ∃ (J : Ideal Gr) (_ : J.IsHopfIdeal k) (_ : _root_.IsReduced (Gr ⧸ J)),
      IsReductive k (Spec[k] (Gr ⧸ J)) ∧ V J ≤ N ∧
      (V (identityComponentIdeal k (Gr ⧸ J))).map (inc J) = ⁅X,X⁆ ∧
      Finite (V J ⊓ C : Subgroup (Pt Gr)) ∧
      (N : Set (Pt Gr)) = (V J : Set (Pt Gr)) * (C : Set (Pt Gr)) ∧
      ∃ L : Ideal A, vanishingIdeal k Gr ⁅X,X⁆ = extendIdeal F k L := by
  intro N C X
  have := isReduced_of_isReductive hk
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K
    (identityComponentIdeal k (Gr ⧸ K))
  have : IsDomain (Gr ⧸ I₀) := isDomain_of_bialgEquiv e
  have hr : IsReductive k (Spec[k] (Gr ⧸ I₀)) :=
    isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal hk)
  have hx : V I₀ = X := comap_points K _
  obtain ⟨J,hJ,hred,hm,hn,hd,hfin,he⟩ := supplement I₀ hr
  rw [← hx]
  exact ⟨J,hJ,hred,hm,hn,hd,hfin,he,defined_derived I₀ (defined_component_ideal K hf)⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

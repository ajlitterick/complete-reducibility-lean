import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.GroundSubgroup
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.SchemeKernel

/-! # Rational supplements in Lemma 7.1

Over an arbitrary field we obtain a subgroup scheme whose geometric
reduction is a supplement in Lemma 3.1. Over a perfect field the
subgroup itself can be taken geometrically reduced and reductive.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F k A B D : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I

variable (F) in
/-- L defines the subgroup scheme of N over F, and J defines its
reduced geometric image in G. The restriction of the quotient is a
ground morphism onto the quotient, with finite scheme kernel. -/
structure GroundSupplement (K : Ideal (Geo A)) [K.IsHopfIdeal k]
    (j : Geo A →ₐc[k] Geo D) (π : Geo B →ₐc[k] Geo D)
    (J : Ideal (Geo A)) [J.IsHopfIdeal k] (L : Ideal D) [L.IsHopfIdeal F] : Prop where
  geometric : GeometricSupplement (k := k) K J
  immersion : GroundImmersion F (scalarQuotient F k L)
  inclusion : GroundImmersion F ((scalarQuotient F k L).comp j)
  image : (pull ((scalarQuotient F k L).comp j)).range = V J
  target : IsReductive k (Spec[k] (Geo B))
  defined : DefinedMap F ((scalarQuotient F k L).comp π)
  onto : Function.Surjective (pull ((scalarQuotient F k L).comp π))
  finite : Finite (pull ((scalarQuotient F k L).comp π)).ker
  scheme_kernel : Module.Finite k (Geo (D ⧸ L) ⧸ kerIdeal ((scalarQuotient F k L).comp π))

variable {K J : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k] [J.IsHopfIdeal k]
  {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)} {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}
  {L : Ideal D} [L.IsHopfIdeal F]
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (Geo A ⧸ K))
local notation "R" => vanishingIdeal k (Geo D) (Subgroup.comap (pull j) (V J))
local notation "m" => scalarQuotient F k L

omit [Algebra.FiniteType F B] in
/-- The centralisation condition used for this supplement in Lemma 7.2. -/
theorem GroundSupplement.central (h : GroundNormaliser F K j π) (s : GroundSupplement F K j π J L)
    (hm : IsReductive k (Spec[k] (Geo (D ⧸ L)))) :
    ∀ x ∈ (pull π).ker, ∀ y ∈ (V (identityComponentIdeal k (Geo (D ⧸ L)))).map (pull (m)),
      Commute x y := by
  have := isReduced_of_isReductive hm
  have := isReduced_of_isReductive s.geometric.reductive
  have := isReduced_of_isReductive h.actor
  have := (comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (Geo A ⧸ K))).1
  have he := component_closed_image ((m).comp j)
  rw [s.image] at he
  have he' := component_closed_image (mkH J)
  rw [inc_range] at he'
  intro x hx y hy
  apply h.component_central x hx y
  apply commutator_le_self _
  rw [comap_points K,← s.geometric.component,he',← he,kPointsPullHom_comp,← Subgroup.map_map]
  exact ⟨y,hy,rfl⟩

variable [Algebra.IsAlgebraic F k] [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] B)]

omit [Algebra.IsAlgebraic F k] in
private theorem ground_supplement (h : GroundNormaliser F K j π)
    (hg : GeometricSupplement (k := k) K J) [Ideal.IsHopfIdeal k (extendIdeal F k L)]
    (he : V (extendIdeal F k L) = V R) : GroundSupplement F K j π J L := by
  have hi := submodel_image L h hg he
  have hr := hg.restriction h.immersion.surj h.image h.onto h.kernel
    (scalarQuotient_surjective F k L) hi
  exact ⟨hg,scalar_immersion _,immersion_restriction L h.immersion,hi,h.supplement.1,
    defined_restriction L h.quotient,hr.1,hr.2.1,hr.2.2⟩

/-- Lemma 7.1 over an arbitrary field, allowing a non-smooth subgroup
scheme and taking the geometric reduction for Lemma 3.1. -/
theorem lemma_7_1_scheme (h : GroundNormaliser F K j π) :
    ∃ (J : Ideal (Geo A)) (_ : J.IsHopfIdeal k) (L : Ideal D) (_ : L.IsHopfIdeal F),
      GroundSupplement F K j π J L := by
  obtain ⟨J,_,hg,hs⟩ := h.stable_geometric
  have ht := hs.comap (ρ := twistAction F k D) (f := pull j)
    (fun γ => h.immersion.defined.transport γ.toAlgHom)
  obtain ⟨L,_,_,_,he⟩ := stable_thickening _ (stable_vanishing ht)
  exact ⟨J,inferInstance,L,inferInstance,ground_supplement h hg he⟩

/-- Journal Lemma 7.1 over a perfect field. The subgroup is defined
over F, its geometric fibre is reductive, and the restriction of π is
an F-defined isogeny. -/
theorem lemma_7_1 [PerfectField F] (h : GroundNormaliser F K j π) :
    ∃ (J : Ideal (Geo A)) (_ : J.IsHopfIdeal k) (L : Ideal D) (_ : L.IsHopfIdeal F),
      GroundSupplement F K j π J L ∧ IsReductive k (Spec[k] (Geo (D ⧸ L))) ∧
        IsDefinedOver F ((ClosedSubgroupScheme.ofHopfIdeal k (Geo A) J).pointsSubgroup (baseSpec k)) := by
  obtain ⟨J,_,hg,hs⟩ := h.stable_geometric
  have ht := hs.comap (ρ := twistAction F k D) (f := pull j)
    (fun γ => h.immersion.defined.transport γ.toAlgHom)
  obtain ⟨L,he⟩ := perfect_ideal _ (stable_vanishing ht)
  have hL : (extendIdeal F k L).IsHopfIdeal k := he ▸ isHopfIdeal_vanishingIdeal k _ _
  have : L.IsHopfIdeal F := (isHopfIdeal_extendIdeal_iff F k L).mp hL
  have := isReduced_of_isReductive hg.reductive
  refine ⟨J,inferInstance,L,inferInstance,ground_supplement h hg ?_,submodel_reductive L h hg he,?_⟩
  · ext x
    rw [mem_killSubgroup_iff,mem_killSubgroup_iff,he]
  apply perfect_defined
  · rwa [algPoints_ofHopf]
  rw [algPoints_ofHopf,vanishingIdeal_killSubgroup]
  exact fun x hx => (mem_killSubgroup_iff J x).mpr hx

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

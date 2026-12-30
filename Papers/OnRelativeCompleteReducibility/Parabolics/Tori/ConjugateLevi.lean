import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.CentralizerIn
import AlgGroups.Structure.Dynamic.DoubleCell
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusIntersections
import Papers.OnRelativeCompleteReducibility.Parabolics.Restriction

/-!
# Conjugating allowed representatives while fixing H

Given two allowed Levi witnesses for H, move the first cocharacter
by a point of the connected centraliser in K until it commutes with
the second. Write that point as p u q inside the centraliser.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section General

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Right multiplication of the conjugator by a point of P(c)
leaves the conjugated parabolic unchanged. -/
theorem dynamicParabolic_conj_mul_of_mem (c : Cocharacter k (Spec[k] A))
    (g : Points (Spec[k] A) (baseSpec k)) {p : Points (Spec[k] A) (baseSpec k)}
    (hp : p ∈ dynamicParabolic k A c) :
    dynamicParabolic k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ (g * p)) c) =
      dynamicParabolic k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) := by
  ext x
  rw [mem_dynamicParabolic_conj_iff, mem_dynamicParabolic_conj_iff, mul_inv_rev,
    show p⁻¹ * g⁻¹ * x * (g * p) = p⁻¹ * (g⁻¹ * x * g) * p by group,
    ← mem_dynamicParabolic_conj_iff, dynamicParabolic_conj_of_mem _ _ _ hp]

/-- A point of K conjugates an allowed cocharacter to one from K. -/
theorem ClosedSubgroupScheme.exists_conjugate_cocharacter
    {K : ClosedSubgroupScheme (Spec[k] A)} (c : Cocharacter k K.carrier)
    {g : Points (Spec[k] A) (baseSpec k)} (hg : g ∈ K.pointsSubgroup (baseSpec k)) :
    ∃ d, K.cocharacter k d =
      Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) (K.cocharacter k c) := by
  obtain ⟨x, rfl⟩ := hg
  exact ⟨_, cocharacter_conj_point K x c⟩

end General

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H L M P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Factor any point of a connected reduced subgroup containing c
using the ambient parabolic and opposite unipotent subgroup. -/
theorem CocharFactorsThrough.exists_parabolic_unipotent_parabolic
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    {g : Points (Spec[k] A) (baseSpec k)}
    (hg : g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)) :
    let X := (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)
    ∃ p ∈ dynamicParabolic k A c ⊓ X, ∃ u ∈ dynamicUnipotent k A c.neg ⊓ X,
      ∃ q ∈ dynamicParabolic k A c ⊓ X, g = p * u * q := by
  have : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  let f := hopfQuotientPoints (k := k) I
  obtain ⟨x, hx⟩ : ∃ x, f x = g := (hopfQuotientPoints_range (k := k) I).ge hg
  obtain ⟨p, hp, u, hu, q, hq, he⟩ :=
    GroupScheme.exists_parabolic_unipotent_parabolic (k := k) (A := A ⧸ I) (cocharRestrict I c hc) x
  have hf (y : Points (Spec[k] (A ⧸ I)) (baseSpec k)) :
      f y ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) :=
    (hopfQuotientPoints_range (k := k) I).le ⟨y, rfl⟩
  rw [← comap_dynamicParabolic I hc] at hp hq
  rw [← cocharRestrict_neg I _ hc, ← comap_dynamicUnipotent] at hu
  have hp' : f p ∈ dynamicParabolic k A c := hp
  have hu' : f u ∈ dynamicUnipotent k A c.neg := hu
  have hq' : f q ∈ dynamicParabolic k A c := hq
  refine ⟨f p, Subgroup.mem_inf.mpr ⟨hp', hf p⟩, f u, Subgroup.mem_inf.mpr ⟨hu', hf u⟩,
    f q, Subgroup.mem_inf.mpr ⟨hq', hf q⟩, ?_⟩
  change f x = g at hx
  rw [← hx, he, map_mul, map_mul]

/-- Any two cocharacters of a connected closed subgroup can be
made to commute by conjugating only one of them inside the subgroup. -/
theorem CocharFactorsThrough.exists_conj_commuting
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {c d : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (hd : CocharFactorsThrough I d) :
    ∃ g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k),
      CocharFactorsThrough (dynamicLeviIdeal k A d)
        (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) := by
  obtain ⟨T, hT, ht⟩ := exists_isMaxTorusIdeal_of_cocharFactorsThrough I d hd
  obtain ⟨x, hx⟩ := exists_cocharFactorsThrough_cocharConj_of_le I c hc hT
  let g := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I) x
  refine ⟨Spec.mapMulEquiv g, ?_, fun a ha => hx a (ht ha)⟩
  exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mpr (killsIdeal_kPointsPullHom_mk I x)

/-- The conjugating element can be taken inside C_K(H)° even when
the original representatives lie in different maximal tori. -/
theorem exists_conj_commuting_in_centralizer (c d : Cocharacter k K.carrier)
    (hc : H ≤ dynamicLevi k A (K.cocharacter k c))
    (hd : H ≤ dynamicLevi k A (K.cocharacter k d)) :
    ∃ g ∈ ((K.centralizerOfPoints H).identityComponent k A).pointsSubgroup (baseSpec k),
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k d))
        (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) (K.cocharacter k c)) := by
  obtain ⟨a, ha⟩ := (K.exists_cocharacter_centralizerOfPoints_iff H _).mpr ⟨⟨c, rfl⟩, hc⟩
  obtain ⟨b, hb⟩ := (K.exists_cocharacter_centralizerOfPoints_iff H _).mpr ⟨⟨d, rfl⟩, hd⟩
  rw [← ha, ← hb]
  exact (cocharFactorsThrough_identityComponentIdeal _ a).exists_conj_commuting
    (cocharFactorsThrough_identityComponentIdeal _ b)

end AlgebraicGeometry.GroupScheme

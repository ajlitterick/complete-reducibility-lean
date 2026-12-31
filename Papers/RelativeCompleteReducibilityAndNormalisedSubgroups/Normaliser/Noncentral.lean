import AlgGroups.Structure.Dynamic.IdentityComponent
import AlgGroups.Structure.Dynamic.ReductiveIntersection
import AlgGroups.Structure.Levi.TorusCentraliser
import CompleteReducibility.FiniteAmbient
import CompleteReducibility.RelativeCR

/-! # The centraliser in Remark 3.7 -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B]
  (K : ClosedSubgroupScheme (Spec[k] A))
local notation "K₀" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A K) (baseSpec k)
local notation "C" => centralizer (SetLike.coe K₀)
local notation "N" => normalizer (SetLike.coe K₀)

/-- The centraliser of K° is contained in the proper R-Levi given by the
centraliser of any noncentral torus S in K. -/
theorem remark_3_7_centralizer (hG : IsReductive k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] (hS : IsTorusIdeal k A I)
    (hle : ClosedSubgroupScheme.ofHopfIdeal k A I ≤ K)
    (hn : ¬ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤ center (Points (Spec[k] A) (baseSpec k))) :
    let S := (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)
    C ≤ centralizer (S : Set (Points (Spec[k] A) (baseSpec k))) ∧ IsRelativeRLevi k A K (centralizer (S : Set (Points (Spec[k] A) (baseSpec k)))) ∧
      centralizer (S : Set (Points (Spec[k] A) (baseSpec k))) ≠ ⊤ ∧ ¬ IsRelativelyGIrreducible k A K C := by
  intro S
  have := hS.isDomain
  have hl : S ≤ K₀ := ClosedSubgroupScheme.pointsSubgroup_mono
    ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I _).mpr
      (K.identityComponentIdeal_le_of_domain I hle)) _
  have hc : C ≤ centralizer (S : Set (Points (Spec[k] A) (baseSpec k))) := centralizer_le hl
  have hv := hS.centralizer_isRelativeRLevi (ClosedSubgroupScheme.pointsSubgroup_mono hle _)
  have hp : centralizer (S : Set (Points (Spec[k] A) (baseSpec k))) ≠ ⊤ := fun he => hn (centralizer_eq_top_iff_subset.mp he)
  refine ⟨hc,hv,hp,fun h => ?_⟩
  obtain ⟨c,he⟩ := hv
  rw [he] at hc
  exact hp (he.trans (dynamicLevi_eq_top_of_dynamicParabolic_eq_top hG _
    (h c (hc.trans (dynamicLevi_le_dynamicParabolic _ _ _)))))

/-- If the quotient is finite, every subgroup is irreducible, in particular
the trivial image of the centraliser. -/
theorem remark_3_7 [Finite (WithConv (B →ₐ[k] k))]
    (π : N →* Points (Spec[k] B) (baseSpec k)) (hk : π.ker = Subgroup.subgroupOf C N) :
    (Subgroup.subgroupOf C N).map π = ⊥ ∧
      IsGIrreducible k B ((Subgroup.subgroupOf C N).map π) ∧
      ∀ H : Subgroup (Points (Spec[k] B) (baseSpec k)), IsGIrreducible k B H := by
  rw [← hk]
  exact ⟨(Subgroup.map_eq_bot_iff _).mpr le_rfl,irreducible_of_finite_ambient _,irreducible_of_finite_ambient⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

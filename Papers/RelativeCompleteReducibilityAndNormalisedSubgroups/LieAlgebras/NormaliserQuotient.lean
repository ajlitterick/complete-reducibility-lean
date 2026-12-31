import CompleteReducibility.Lie.QuotientCriterion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.LieAlgebras.LiePreimages
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Supplement

/-! # Relative complete reducibility of Lie subalgebras, journal Theorem 6.2 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "dπ" f:max => PointDerivation.map (k := k) f
local notation:max "Lie" I:max => pointDerivationKill (k := k) I

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "X₀" => Subgroup.map (inc K) (V D₀)
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ
include hG hK

set_option maxHeartbeats 800000 in
/-- Common comparison for the subalgebra in 6.2 and tuple entries in 6.5. -/
theorem lie_comparison (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hr : kerIdeal π = vanishingIdeal k Nₐ (pull π).ker)
    (Z : Set (PointDerivation k Nₐ)) :
    LieCR (V K) ((subgroupLieMap k Rₙ) '' Z) ↔ LieCR ⊤ ((dπ π) '' Z) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  obtain ⟨J,_,_,hm,_,hd,_,_,⟨m,he,hres⟩,_⟩ := lemma_3_1 hG K hK
  obtain ⟨hq,hf,hfin⟩ := hres B π hs hk
  have hx : X₀ ≤ V Rₙ := by
    rw [← comap_points K D₀]
    exact fun x hx => (mem_killSubgroup_iff _ _).mpr fun a ha =>
      (mem_killSubgroup_iff _ _).mp hx a ((reduced_normaliser I₀).1 ha)
  let L := (I₀).map (Ideal.Quotient.mk Rₙ)
  have : L.IsHopfIdeal k := isHopfIdeal_map_mk Rₙ I₀
  have eq : (X₀).comap (inc Rₙ) = V L := by
    rw [← comap_points K D₀]
    ext x
    rw [mem_comap,mem_killSubgroup_iff,mem_killSubgroup_iff]
    exact (killsIdeal_map_mk_iff Rₙ I₀ x).symm
  have hn : (V L).Normal := by
    rw [← eq,← comap_points K D₀]
    constructor
    intro x hx' g
    have hg := (reduced_normaliser I₀).2.le ((inc_range Rₙ).le ⟨g,rfl⟩)
    rw [mem_comap,map_mul,map_mul,map_inv,mem_killSubgroup_iff]
    exact ((mem_normaliserPoints_iff I₀ _).mp hg _ ((mem_killSubgroup_iff _ _).mp hx')).1
  have hmi : V (identityComponentIdeal k (A ⧸ J)) ≤ (V L).comap (pull m) := by
    rw [← eq,Subgroup.comap_comap,← kPointsPullHom_comp,he,← Subgroup.map_le_iff_le_comap,hd]
    exact commutator_le_self _
  rw [lieCR_iff_conj_actor hG,lie_restrict_test Rₙ _ hx,eq]
  refine lie_quotient_test hm hq m π hs hf hfin hr L hn hmi ?_ Z
  intro c hc
  rw [← eq] at hc
  exact normaliser_kernel_levi K hK π hk c hc

/-- Journal Theorem 6.2 for a Lie subalgebra of the reduced normaliser,
with π supplied as a surjection with scheme kernel C. -/
theorem theorem_6_2 (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hr : kerIdeal π = vanishingIdeal k Nₐ (pull π).ker)
    (Z : LieSubalgebra k (PointDerivation k Nₐ)) :
    LieCR (V K) (Z.map (PointDerivation.mapLieHom (mkH Rₙ)) : Set (PointDerivation k A)) ↔
      LieCR ⊤ (Z.map (PointDerivation.mapLieHom π) : Set (PointDerivation k B)) :=
  lie_comparison hG K hK π hs hk hr Z

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

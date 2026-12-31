import AlgGroups.Structure.GIT.TupleOrbits.Subspace
import CompleteReducibility.Relative.QuotientCriterion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Supplement

/-! # Acting subgroups in the normaliser and its quotient

The acting subgroups of the normaliser and the quotient.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open DisconnectedKempf RelativeOrbit
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

variable (hG : IsReductive k (Spec[k] A))
  (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Tₙ" => Subgroup.comap (inc Rₙ) (V K)
include hK

theorem actor_in_normaliser : (Tₙ).map (inc Rₙ) = V K := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  apply map_comap_eq_self
  rw [inc_range,(reduced_normaliser I₀).2]
  intro x hx
  obtain ⟨g,rfl⟩ := (inc_range (k := k) K).ge hx
  rw [mem_normaliserPoints_iff]
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (comap_points K D₀).le ((mem_killSubgroup_iff I₀ _).mpr hy)
  have h (a : Pt (A ⧸ K)) : KillsIdeal k A I₀ (inc K a * inc K z * (inc K a)⁻¹) :=
    (mem_killSubgroup_iff I₀ _).mp ((comap_points K D₀).ge
      ⟨_,(inferInstance : (V D₀).Normal).conj_mem z hz a,by rw [map_mul,map_mul,map_inv]⟩)
  exact ⟨h _,by simpa using h g⁻¹⟩

include hG

theorem image_actor_component [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
  (hk : (pull π).ker = Subgroup.comap (inc Rₙ) (centraliserPoints k I₀))
    :
    V (identityComponentIdeal k B) ≤ (Tₙ).map (pull π) := by
  obtain ⟨J,_,_,_,_,hd,_,_,⟨m,he,hres⟩,_⟩ := lemma_3_1 hG K hK
  obtain ⟨_,hf,_⟩ := hres B π hs hk
  intro y hy
  obtain ⟨x,hx,rfl⟩ := component_le_image (m.comp π) hf hy
  refine ⟨pull m x,?_,rfl⟩
  change inc Rₙ (pull m x) ∈ V K
  rw [← MonoidHom.comp_apply,← kPointsPullHom_comp,he]
  have h₁ := hd.le (show inc J x ∈ (V (identityComponentIdeal k (A ⧸ J))).map (inc J)
    from ⟨x,hx,rfl⟩)
  obtain ⟨z,_,hz⟩ := commutator_le_self _ h₁
  exact (inc_range (k := k) K).le ⟨z,hz⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

import AlgGroups.Structure.Lie.AdjointComponentTwist
import ReductiveReps.Isomorphism.LeviComponentCovers
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Height

/-! # The twist has Serre height below three -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [_root_.IsReduced B] {U : Type u} [AddCommGroup U] [Module k U]
local notation "Q" => WithConv (B →ₐ[k] k)
local notation "J" => identityComponentIdeal k B
local notation "Q₀" => WithConv ((B ⧸ J) →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation "L" => PointDerivation k B
variable (σ : Representation k (WithConv (B →ₐ[k] k)) U)
local notation "ρ" => Representation.linHom σ (AdRep k B)

theorem below (hs : ∀ g ∈ V J, σ g = 1)
    (hB : IsReductive k (Spec[k] B)) (hd : algDim (B ⧸ J) ≤ 3)
    (T : Ideal (B ⧸ J)) [T.IsHopfIdeal k] [IsDomain ((B ⧸ J) ⧸ T)]
    (hT : IsMaxTorusIdeal k (B ⧸ J) T)
    (b : (reductiveRootDatum T (isReductive_quotient_identityComponentIdeal hB) hT).Base) :
    BelowSerreBound T (isReductive_quotient_identityComponentIdeal hB) hT b
      ((ρ).comp (inc J)) 3 := by
  intro χ hχ
  by_cases hz : χ = 0
  · rw [hz,serreHeight_zero]
    decide
  obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  have hv : ∃ x : U, f x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  obtain ⟨x,hx⟩ := hv
  obtain ⟨z,he⟩ := (bijective_subgroupLieMap_identityComponentIdeal k B).surjective (f x)
  have hm : z ∈ pdWeightSpace T hT.isTorus χ := by
    apply mem_pdWeightSpace_of_Ad hT.isTorus
    intro g hg
    apply subgroupLieMap_injective J
    rw [subgroupLieMap_Ad,map_smul,he]
    have h := LinearMap.congr_fun ((mem_wt.mp hf) g hg) x
    rw [linHom_adjoint_component_action σ hs] at h
    exact h
  apply height T (isReductive_quotient_identityComponentIdeal hB) hT b hd
    ⟨χ,(mem_rootSet_iff _ _ _).mpr ⟨hz,?_⟩⟩
  intro h
  rw [h,Submodule.mem_bot] at hm
  exact hx (he.symm.trans ((congrArg _ hm).trans (map_zero _)))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

import AlgGroups.Structure.RootDatum.DimRootBound
import ReductiveReps.LowHeight.Definition
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Regular

/-! # The regular module has Serre height exactly zero -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [_root_.IsReduced B]
local notation "Pt" => WithConv (B →ₐ[k] k)
local notation "I" => identityComponentIdeal k B
local notation "V₀" => killSubgroup (k := k) I
local notation "inc₀" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

/-- A torus and positive system witnessing n(V) = 0 and hence the
height hypothesis of Theorem 4.3(1). -/
def RegularHeightZero (hB : IsReductive k (Spec[k] B)) : Prop :=
  let hZ := isReductive_quotient_identityComponentIdeal hB
  let ρ := (regular k Pt).comp inc₀
  ∃ (J : Ideal (B ⧸ I)) (_ : J.IsHopfIdeal k) (_ : IsDomain ((B ⧸ I) ⧸ J))
    (hJ : IsMaxTorusIdeal k (B ⧸ I) J) (b : (reductiveRootDatum J hZ hJ).Base),
    IsGreatest {n : ℤ | ∃ χ, wt J ρ χ ≠ ⊥ ∧ serreHeight J hZ hJ b χ = n} 0 ∧
    BelowSerreBound J hZ hJ b ρ 2

theorem regular_height (hB : IsReductive k (Spec[k] B)) (h : Nat.card Pt = 2) :
    (V₀).relIndex ⊤ = 2 ∧ RegularHeightZero hB := by
  have : Finite Pt := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have : Nontrivial B := ⟨0,1,fun he =>
    zero_ne_one ((map_zero (1 : Pt).ofConv).symm.trans
      ((congrArg (1 : Pt).ofConv he).trans (map_one _)))⟩
  have hd : algDim (B ⧸ I) = 0 := by
    rw [algDim_quotient_identityComponentIdeal]
    exact (algDim_eq_zero_iff_finite_algHom (k := k)).mpr
      (Finite.of_injective toConv WithConv.toConv_injective)
  have hv : V₀ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨g,rfl⟩ := exists_kPointsPullHom_mk_eq I ((mem_killSubgroup_iff _ _).mp hx)
    rw [eq_one_of_algDim_eq_zero_of_isDomain hd g,map_one]
    exact one_mem _
  refine ⟨by rw [hv,relIndex_top_right,index_bot,h],?_⟩
  obtain ⟨J,hJ⟩ := exists_isMaxTorusIdeal (k := k) (B ⧸ I)
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  have hZ := isReductive_quotient_identityComponentIdeal hB
  have := finite_rootSet_subtype J hJ
  have := moduleFinite_charLattice J hJ.isTorus
  have := isReduced_reductiveRootDatum J hZ hJ
  obtain ⟨b,_⟩ := (reductiveRootDatum J hZ hJ).exists_base_dominant 0
  have hx := algDim_add_ncard_rootSet_le J hZ hJ
  rw [hd] at hx
  have he : rootSet J hJ.isTorus = ∅ :=
    (Set.ncard_eq_zero (finite_rootSet J hJ.isTorus)).mp (by omega)
  have empty : IsEmpty (rootSet J hJ.isTorus) := ⟨fun ⟨_,ha⟩ => by rw [he] at ha; exact ha⟩
  have hh (χ : CharLattice k J) : serreHeight J hZ hJ b χ = 0 := by
    exact Finset.sum_eq_zero fun i _ => isEmptyElim i
  refine ⟨J,inferInstance,inferInstance,hJ,b,⟨⟨0,?_,hh 0⟩,?_⟩,?_⟩
  · let z : Pt → k := fun _ => 1
    have hz : z ∈ wt J ((regular k Pt).comp inc₀) 0 := by
      intro t ht
      rw [show Multiplicative.ofAdd (0 : CharLattice k J) = 1 from rfl,map_one,one_smul]
      rfl
    intro hz'
    have hz₀ : z = 0 := by simpa [hz'] using hz
    exact one_ne_zero (congrFun hz₀ 1)
  · rintro n ⟨χ,_,rfl⟩
    exact (hh χ).le
  · intro χ _
    rw [hh]
    decide

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

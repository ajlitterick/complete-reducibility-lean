import AlgGroups.Structure.Tori.ToralKernelComponent
import CompleteReducibility.ComponentAction
import CompleteReducibility.Semisimplicity.ComponentCriterion
import CompleteReducibility.Semisimplicity.SerreConverse

/-! # Transfer of the height theorem across the component group

Passage from Serre's connected theorem to a possibly disconnected
group. The component index here is essential in positive characteristic.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A] {W : Type v} [AddCommGroup W]
  [Module k W] [FiniteDimensional k W]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
local notation "I" => identityComponentIdeal k A

set_option maxHeartbeats 600000 in
/-- A tame quotient by the intersection with the identity component
allows Serre 5.4 to be used without a connectedness hypothesis on G. -/
theorem serre_semisimplicity_of_component (p : ℕ) [Fact p.Prime] [CharP k p] (hr : IsReductive k (Spec[k] A))
    (T : Ideal (A ⧸ I)) [T.IsHopfIdeal k] [IsDomain ((A ⧸ I) ⧸ T)]
    (hT : IsMaxTorusIdeal k (A ⧸ I) T)
    (b : (reductiveRootDatum T (isReductive_quotient_identityComponentIdeal hr) hT).Base)
    (ρ : Representation k (Pt A) W) (hρ : IsRational ρ)
    (hb : BelowSerreBound T (isReductive_quotient_identityComponentIdeal hr) hT b
      (ρ.comp (inc I)) p) (Y : Subgroup (Pt A))
    (ht : ¬ p ∣ (V I).relIndex Y) :
    (IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom) →
      (ρ.restrict Y).IsSemisimpleRepresentation) ∧
    (ExceptionalRankBound T (isReductive_quotient_identityComponentIdeal hr) hT b p →
      IsTorusIdeal k A (closureIdentityIdeal ρ.ker) →
      (ρ.restrict Y).IsSemisimpleRepresentation →
      IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom)) := by
  have hi : (Subgroup.relIndex (V I ⊓ Y) Y : k) ≠ 0 := by
    rw [inf_relIndex_right]
    exact mt (CharP.cast_eq_zero_iff k p _).mp ht
  have hk : (inc I).ker ≤ Subgroup.center (Pt (A ⧸ I)) := by
    intro x hx
    have hx1 : x = 1 := kPointsPullHom_mk_injective I ((MonoidHom.mem_ker.mp hx).trans (map_one _).symm)
    exact hx1.symm ▸ (Subgroup.center _).one_mem
  have hcr := cr_on_cover_iff (mkH I) (inc_range I) Y
    (isReductive_quotient_identityComponentIdeal hr) hr hk hi
  have hss := semisimple_on_cover_iff (mkH I) (inc_range I) Y ρ hi
  have hr' := hρ.comp_pull (mkH I)
  exact ⟨fun hc => hss.mp (hr'.semisimple_restrict_of_belowSerreBound hb (hcr.mpr hc)),
    fun hex hd hs => hcr.mp (hr'.cr_of_semisimple_restrict_of_belowSerreBound hb
      (toral_kernel_component ρ hd) hex (hss.mpr hs))⟩

end AlgebraicGeometry.GroupScheme

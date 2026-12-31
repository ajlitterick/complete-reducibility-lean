import AlgGroups.Structure.Subgroups.NestedPoints
import AlgGroups.Structure.Tori.SolvablePullbacks
import ReductiveReps.UnipotentRadical
import CompleteReducibility.Semisimplicity.ComponentCriterion

/-! # Reductivity and the characteristic-zero semisimplicity theorem

Characteristic zero and the reductivity implication of Serre 5.4.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

/-- A semisimple rational action remains semisimple on the identity component. -/
theorem semisimple_on_identity {ρ : Representation k (Pt A) W} {Y : Subgroup (Pt A)}
    (hY : IsZariskiClosedPoints Y) (h : (ρ.restrict Y).IsSemisimpleRepresentation) :
    Representation.IsSemisimpleRepresentation (ρ.comp (inc (closureIdentityIdeal Y))) := by
  let J := closureIdentityIdeal Y
  have hj : V J ≤ Y := fun _ hx => mem_of_mem_killSubgroup_closureIdentityIdeal hY hx
  have : ((V J).subgroupOf Y).Normal := by
    constructor
    intro x hx g
    exact conj_mem_killSubgroup_closureIdentityIdeal (g := g.1)
      (fun _ hy => Y.mul_mem (Y.mul_mem g.2 hy) (Y.inv_mem g.2)) hx
  refine (h.restrict_normal ((V J).subgroupOf Y)).of_same_operators ?_ ?_
  · intro g
    obtain ⟨x,hx⟩ := (inc_range J).ge (show g.1.1 ∈ V J from g.2)
    exact ⟨x,congrArg ρ hx⟩
  · intro g
    have hg : inc J g ∈ V J := (inc_range J).le ⟨g,rfl⟩
    exact ⟨⟨⟨inc J g,hj hg⟩,hg⟩,rfl⟩

/-- A connected unipotent radical killed by an action with toral connected
kernel is trivial. -/
theorem reductive_of_radical_in_toral_kernel (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (H : Subgroup (Pt A)) (hH : IsTorusIdeal k A (closureIdentityIdeal H))
    (hk : (unipotentRadicalPoints k (A ⧸ J)).map (inc J) ≤ H) :
    IsReductive k (Spec[k] (A ⧸ J)) := by
  let U := unipotentRadicalIdeal k (A ⧸ J)
  have : IsDomain ((A ⧸ J) ⧸ U) := (unipotentRadical_spec (k := k) (A := A ⧸ J)).1
  have : U.IsPrime := (Ideal.Quotient.isDomain_iff_prime U).mp inferInstance
  let I := Ideal.comap (Ideal.Quotient.mk J) U
  have : I.IsHopfIdeal k := (comap_mk_hopfIdeal_properties (k := k) J U).1
  have hv : vanishingIdeal k A H ≤ I := by
    intro a ha
    change Ideal.Quotient.mk J a ∈ U
    rw [← vanishingIdeal_killSubgroup (k := k) U]
    refine (mem_vanishingIdeal_iff _ _ _ _).mpr fun x hx =>
      (mem_vanishingIdeal_iff _ _ _ _).mp ha (inc J x) (hk ⟨x,?_,rfl⟩)
    exact (killsIdeal_unipotentRadicalIdeal_iff _).mp ((mem_killSubgroup_iff _ _).mp hx)
  have ht := closureIdentityIdeal_le H I hv (killsIdeal_one I)
  rw [isReductive_iff_unipotentRadical_trivial,← unipotentRadicalPoints_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  apply mem_bot.mpr
  apply kPointsPullHom_mk_injective J
  rw [map_one]
  exact eq_one_of_isSemisimplePoint_of_isUnipotentPoint
    (isSemisimplePoint_of_killsIdeal_isTorus _ hH.isTorus
      (fun a ha => (killsIdeal_unipotentRadicalIdeal_iff x).mpr hx _ (ht ha)))
    (isUnipotentPoint_kPointsPullHom _ (unipotentRadicalPoints_normal_and_unipotent.2 x hx))

/-- Nondegeneracy and semisimplicity imply reductivity in any characteristic. -/
theorem IsRational.reductive_of_semisimple {ρ : Representation k (Pt A) W}
    (hρ : IsRational ρ) {Y : Subgroup (Pt A)} (hY : IsZariskiClosedPoints Y)
    (hd : IsTorusIdeal k A (closureIdentityIdeal ρ.ker))
    (hs : (ρ.restrict Y).IsSemisimpleRepresentation) :
    IsReductive k (Spec[k] (A ⧸ closureIdentityIdeal Y)) := by
  apply reductive_of_radical_in_toral_kernel _ _ hd
  exact Subgroup.map_le_iff_le_comap.mpr
    ((hρ.comp_pull _).radical_le_ker (semisimple_on_identity hY hs))

/-- Serre 5.4 in characteristic zero, also for a disconnected ambient group. -/
theorem serre_semisimplicity_zero [CharZero k] (hr : IsReductive k (Spec[k] A))
    (ρ : Representation k (Pt A) W) (hρ : IsRational ρ)
    (Y : Subgroup (Pt A)) (hY : IsZariskiClosedPoints Y) :
    (IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom) →
      (ρ.restrict Y).IsSemisimpleRepresentation) ∧
    (IsTorusIdeal k A (closureIdentityIdeal ρ.ker) →
      (ρ.restrict Y).IsSemisimpleRepresentation →
      IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom)) :=
  ⟨hρ.semisimple_restrict_charZero hr hY,fun hd hs =>
    isGCompletelyReducible_of_isReductive_closureIdentity hr hY
      (hρ.reductive_of_semisimple hY hd hs)⟩

end AlgebraicGeometry.GroupScheme

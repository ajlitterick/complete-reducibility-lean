import AlgGroups.Structure.Lie.Separability.CentralProduct
import AlgGroups.Structure.Lie.Separability.InnerAction
import AlgGroups.Structure.SimpleFactors.Classification

/-! # Separability from the simple factors

Each simple factor acts on itself by conjugation and has finite
centre. Separability of the whole factor therefore gives trivial
central Lie algebra. Adjoin the factors to the central torus one by
one and apply the direct-sum calculation. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "𝓘" X:max => vanishingIdeal k A X
local notation:max "𝓛" X:max => pointDerivationKill (k := k) (𝓘 X)
local notation "Idx" => GroupRootComponent I hred hT
local notation "G₀" => radicalPoints k A
local notation "G" => simpleFactorPoints I hred hT
local notation "K" C:max => simpleFactorIdeal I hred hT C

private theorem factor_inner (C : Idx)
    (habs : ∀ X : Subgroup (Pt (A ⧸ K C)), IsSeparablePts X) (H : Subgroup (Pt A)) :
    𝓛 (G C) ⊓ lieFixed H = 𝓛 (G C ⊓ centralizer H) := by
  have h : H ≤ killSubgroup (k := k) (K C) ⊔ centraliserPoints k (K C) := by
    rw [centraliser_points_eq,killSubgroup_simpleFactorIdeal]
    apply le_trans le_top
    rw [← simpleFactorPoints_sup_complementPoints I hred hT C]
    exact sup_le_sup_left (fun _ hy => mem_centralizer_iff.mpr fun _ hx =>
      commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT hx hy) _
  have e := separable_of_inner (K C) habs H h
  rw [IsSeparableFor, relative_centraliser_eq, killSubgroup_simpleFactorIdeal] at e
  exact e.symm

private theorem factor_centre (C : Idx)
    (habs : ∀ X : Subgroup (Pt (A ⧸ K C)), IsSeparablePts X) :
    𝓛 (G C) ⊓ lieFixed (G C) = ⊥ := by
  rw [factor_inner I hred hT C habs]
  apply lie_finite
  apply (finite_centre_inf_derivedPoints I hred hT).subset
  rintro x ⟨hx,hc⟩
  refine ⟨mem_center_iff.mpr fun g => ?_,simpleFactorPoints_le_derivedPoints I hred hT C hx⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := exists_simpleFactor_mul_complement I hred hT C g
  exact ((show Commute y x from mem_centralizer_iff.mp hc y hy).mul_left
    (commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT hx hz).symm).eq

private theorem fixed_sum
    (habs : ∀ (C : Idx) (X : Subgroup (Pt (A ⧸ K C))), IsSeparablePts X)
    (H : Subgroup (Pt A)) (s : Finset Idx) :
    IsDomain (A ⧸ 𝓘 (G₀ ⊔ s.sup G)) ∧
    𝓛 (G₀ ⊔ s.sup G) ⊓ lieFixed H ≤ 𝓛 (centralizer H) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,sup_bot_eq]
    refine ⟨isDomain_quotient_radicalIdeal,inf_le_of_left_le ?_⟩
    exact pointDerivationKill_anti fun _ ha x hx => ha x (mem_centralizer_iff.mpr
      fun g _ => radicalPoints_central hred g hx)
  | @insert C s hn ih =>
    rw [Finset.sup_insert,sup_left_comm]
    have hnc : G₀ ⊔ s.sup G ≤ centralizer (G C) := by
      refine sup_le (fun _ hx => mem_centralizer_iff.mpr fun g _ =>
        radicalPoints_central hred g hx) (Finset.sup_le fun D hD _ hy => ?_)
      exact mem_centralizer_iff.mpr fun _ hx =>
        commute_of_mem_simpleFactorPoints I hred hT (fun e : C = D => hn (e.symm ▸ hD)) hx hy
    have := simpleFactorPoints_normal I hred hT C
    have : IsDomain (A ⧸ 𝓘 (G C)) := instIsDomainSimpleFactor I hred hT C
    have := ih.1
    obtain ⟨hdom,hs⟩ := lie_fixed_sup (G C) (G₀ ⊔ s.sup G) H hnc
      (factor_centre I hred hT C (habs C))
    refine ⟨hdom,hs.trans (sup_le ?_ ih.2)⟩
    rw [factor_inner I hred hT C (habs C)]
    exact pointDerivationKill_anti fun _ ha x hx => ha x hx.2

theorem separable_of_factors
    (habs : ∀ (C : Idx) (X : Subgroup (Pt (A ⧸ K C))), IsSeparablePts X)
    (H : Subgroup (Pt A)) : IsSeparablePts H := by
  classical
  let : Fintype Idx := Fintype.ofFinite _
  have h := (fixed_sum I hred hT habs H Finset.univ).2
  rw [Finset.sup_univ_eq_iSup,← derivedPoints_eq_iSup_simpleFactorPoints,
    radicalPoints_sup_derivedPoints hred] at h
  refine le_antisymm (pointDerivationKill_radical_centraliserPtsIdeal_le H) ?_
  rw [radical_centraliserPtsIdeal_eq_vanishingIdeal]
  intro D hD
  refine h ⟨?_,hD⟩
  intro a ha
  have hz : a = 0 := (isNilpotent_of_forall_algHom_eq_zero (k := k)
    (fun x => ha (toConv x) (mem_top _))).eq_zero
  rw [hz]
  exact D.toLinearMap.map_zero

end AlgebraicGeometry.GroupScheme

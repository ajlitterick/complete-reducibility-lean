import CompleteReducibility.CoxeterS3G2
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Generators

/-! # The generated subgroup is finite and closed -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "N" => normaliserPoints k K
local notation "C" => centraliserPoints k K
local notation "Rₙ" => vanishingIdeal k A N
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "mat" => GLHopf.pointsEquiv k k n

open scoped Pointwise

omit [IsAlgClosed k] in
private theorem finite_image [CharP k 3] :
    ((Subgroup.closure {turn,perm klein} : Subgroup Pt) : Set Pt).Finite := by
  let D : Set Pt := Set.range perm * (Subgroup.zpowers (transv : Pt) : Set Pt)
  have hm (x : Pt) (hx : x ∈ ({turn,perm klein} : Set Pt)) (y : Pt) (hy : y ∈ D) :
      y * x ∈ D := by
    obtain ⟨_,⟨σ,rfl⟩,_,⟨m,rfl⟩,rfl⟩ := hy
    rcases hx with rfl|hx
    · rw [turn,← mul_assoc, mul_assoc (perm σ),
        ((transv_comm cycle_tail).zpow_right m).symm.eq,← mul_assoc, mul_assoc]
      exact ⟨_,⟨σ * cycle,map_mul _ _ _⟩,_,Subgroup.mul_mem _
        (Subgroup.zpow_mem_zpowers _ _) (Subgroup.mem_zpowers _),rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      rw [hx,mul_assoc,((transv_comm klein_tail).zpow_right m).symm.eq,← mul_assoc]
      exact ⟨_,⟨σ * klein,map_mul _ _ _⟩,_,Subgroup.zpow_mem_zpowers _ _,rfl⟩
  have hfin : IsOfFinOrder (transv : Pt) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3,by decide,transv_cube⟩
  have := hfin.finite_zpowers
  have hD : D.Finite := (Set.finite_range _).mul (Set.toFinite _)
  apply hD.subset
  intro x hx
  refine Subgroup.closure_induction_right (p := fun z _ => z ∈ D) ?_
    (fun y _ x hx hy => hm x hx y hy) ?_ hx
  · exact ⟨_,⟨1,map_one _⟩,_,Subgroup.one_mem _,one_mul _⟩
  · intro y _ z hz hy
    rcases hz with rfl|hz
    · have h : (turn : Pt)⁻¹ = turn * turn := by
        rw [inv_eq_iff_mul_eq_one,← mul_assoc,← sq,← pow_succ]
        exact turn_cube
      have hz : (turn : Pt) ∈ ({turn,perm klein} : Set Pt) := .inl rfl
      rw [h,← mul_assoc]
      exact hm _ hz _ (hm _ hz _ hy)
    · rw [Set.mem_singleton_iff] at hz
      have h : (perm klein : Pt)⁻¹ = perm klein := by
        rw [inv_eq_iff_mul_eq_one,← sq]
        exact klein_square
      rw [hz,h]
      exact hm _ (.inr rfl) _ hy

theorem closed [CharP k 3] : IsZariskiClosedPoints (subgroup (k := k)) := by
  apply isZariskiClosedPoints_of_finite
  apply Set.Finite.of_finite_image _ (kPointsPullHom_mk_injective Rₙ).injOn
  rw [← Subgroup.coe_map,subgroup_image]
  exact finite_image

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

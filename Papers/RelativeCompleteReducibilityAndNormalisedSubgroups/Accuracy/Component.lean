import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Quotient
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Zero
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main

/-! # Accuracy check for the forward implication printed in Theorem 4.3(1) -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation:max "ev" X:max => Spec.mapMulEquiv (R := k) (S := X) (T := k)
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A T
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk T) (identityComponentIdeal k (A ⧸ T))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
local notation:max "Bpts" B:max => WithConv (B →ₐ[k] k)

local notation "H" => (⊤ : Subgroup Npts)
local notation "RelN" => IsRelativelyGCompletelyReducible k A Kₛ
  (Subgroup.map (MulEquiv.toMonoidHom (ev A)) (Subgroup.map (inc Rₙ) H))
local notation:max "V₀" B:max => killSubgroup (k := k) (identityComponentIdeal k B)

variable (k) in
/-- Take G = SL₂ in characteristic two, K its diagonal torus and H the
whole normaliser. The regular π(N)-module has n(V) = 0. Relative complete
reducibility holds but semisimplicity fails, with component index two. -/
theorem theorem_4_3_1_counterexample :
    IsReductive k (Spec[k] A) ∧ IsMaxTorusIdeal k A T ∧ IsReductive k (Spec[k] (A ⧸ T)) ∧
    (inc Rₙ).range = normalizer (D : Set Pt) ∧ centraliserPoints k I₀ = D ∧ RelN ∧
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] (A ⧸ Rₙ)) (hB : IsReductive k (Spec[k] B)),
      Function.Surjective (pull π) ∧ (pull π).ker = Cₙ ∧
      kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker ∧
      Nat.card (Bpts B) = 2 ∧ (V₀ B).relIndex ((H).map (pull π)) = 2 ∧
      FiniteDimensional k (Bpts B → k) ∧ IsRational (regular k (Bpts B)) ∧
      RegularHeightZero hB ∧
      ¬ ((regular k (Bpts B)).restrict ((H).map (pull π))).IsSemisimpleRepresentation := by
  obtain ⟨B,_,_,_,_,π,hs,hk,hi⟩ := exists_lie_quotient T torus_reductive
  obtain ⟨hB,hc⟩ := comparison_points (isReductive_sl k 2) T torus_reductive π hs hk
  have ht : (H).map (pull π) = ⊤ := by rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr hs]
  have hr : RelN := by
    apply (hc ⊤).mpr
    rw [ht,Subgroup.map_top,MonoidHom.range_eq_top.mpr (ev B).surjective]
    exact isGCompletelyReducible_top k B
  obtain ⟨s,hs₀,h⟩ := two_points π hs hk
  have hn : Nat.card (Bpts B) = 2 := Nat.card_eq_two_iff.mpr
    ⟨1,s,hs₀.symm,Set.eq_univ_of_forall fun x => h x⟩
  have : Finite (Bpts B) := Nat.finite_of_card_ne_zero (by rw [hn]; decide)
  have := Fintype.ofFinite (Bpts B)
  obtain ⟨hidx,hzero⟩ := regular_height hB hn
  refine ⟨isReductive_sl k 2,isMaxTorusIdeal_slTorus k 1,torus_reductive,normaliser_range,
    centraliser_eq,hr,B,inferInstance,inferInstance,inferInstance,inferInstance,π,hB,
    hs,hk,hi,hn,?_,inferInstance,regular_rational s hs₀ h,hzero,?_⟩
  · rw [ht,hidx]
  · rw [ht]
    exact regular_not_semisimple s hs₀ h

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

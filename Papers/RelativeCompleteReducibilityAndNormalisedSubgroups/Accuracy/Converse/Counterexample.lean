import AlgGroups.Structure.Morphisms.Quotient.NormaliserQuotient
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Finite
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Witness

/-! # Accuracy check for the converse printed in GLR Theorem 4.3(1) -/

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

local notation "D" => plane (k := k)
local notation:max "Q" B:max => WithConv (B →ₐ[k] k)
local notation:max "J" B:max => identityComponentIdeal k B
local notation:max "W" B:max => (↥D →ₗ[k] PointDerivation k B)
local notation:max "πH" f:max => Subgroup.map (pull f) subgroup

local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "H" => subgroup (k := k)
local notation "ι" => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := A) (T := k))

variable (k) in
/-- In characteristic three let K = GL₂ × T₄ inside GL₆. A transvection
paired with a three-cycle, together with a double transposition, generates H.
The module Hom(D, Lie(N/C)) uses the augmentation space D of the four
singleton blocks. It satisfies the height and nondegeneracy hypotheses and
is semisimple under π(H), although H fails relative complete reducibility. -/
theorem theorem_4_3_1_reverse_counterexample [CharP k 3] :
    IsReductive k (Spec[k] A) ∧ IsReductive k (Spec[k] (A ⧸ K)) ∧
    (identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K) = K ∧
    (inc Rₙ).range = normaliserPoints k K ∧ IsZariskiClosedPoints H ∧
    ¬ IsRelativelyGCompletelyReducible k A Kₛ (Subgroup.map ι (Subgroup.map (inc Rₙ) H)) ∧
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] (A ⧸ Rₙ)) (hB : IsReductive k (Spec[k] B)),
      Function.Surjective (pull π) ∧ (pull π).ker = Subgroup.comap (inc Rₙ) C ∧
      kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker ∧
      FiniteDimensional k (W B) ∧
      ∃ ρ : Representation k (Q B) (W B), IsRational ρ ∧ MeetsBound hB ρ ∧
        IsTorusIdeal k B (closureIdentityIdeal ρ.ker) ∧
        (ρ.restrict (πH π)).IsSemisimpleRepresentation ∧
        3 ∣ Subgroup.relIndex (V (J B)) (πH π) := by
  have := isDomain_dynamicLevi c
  obtain ⟨B,_,_,_,_,π,hs,hk,hr⟩ := smooth_normaliser_quotient (k := k) K
  have hB := reductive_quotient π hs hk
  exact ⟨glHopf_isReductive k 6,reductive,component_eq,normaliser_image,closed,failure,
    B,inferInstance,inferInstance,inferInstance,inferInstance,π,hB,hs,hk,hr,
    inferInstance,witness π hs hk hr hB⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

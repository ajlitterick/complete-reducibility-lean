import AlgGroups.Structure.Morphisms.Quotient.Existence
import AlgGroups.Structure.Radical.DisconnectedImage
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.NotIso
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Radical

/-! # The two reductive quotient groups in Remark 3.2 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Pointwise
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (a : k)
local notation:max "A" => Coords a
local notation:max "N" => WithConv (Coords a →ₐ[k] k)
local notation:max "I" S:max => vanishingIdeal k (Coords a) S
local notation:max "V" J:max => killSubgroup (k := k) J
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "mkH" J:max => Bialgebra.Quotient.mkBialgHom (R := k) J

private theorem quotient_component {B : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [_root_.IsReduced B] (π : B →ₐc[k] A)
    (hs : Function.Surjective (pull π)) (hu : U a ≤ (pull π).ker) :
    IsReductive k (Spec[k] B) ∧ V (identityComponentIdeal k B) = (K a).map (pull π) := by
  let J := I (M a)
  let f := (mkH J).comp π
  have hf : Function.Surjective (pull f) := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨m,hm,z,hz,he⟩ := show x ∈ (M a : Set N) * (U a : Set N) from
      (M_cover a).symm ▸ Set.mem_univ _
    obtain ⟨v,hv⟩ := ((inc_range (k := k) J).trans (killSubgroup_vanishingIdeal_eq
      (M_closed a))).ge hm
    refine ⟨v,?_⟩
    change m * z = x at he
    rw [kPointsPullHom_comp,MonoidHom.comp_apply,hv,← he,map_mul,MonoidHom.mem_ker.mp (hu hz),
      mul_one]
  refine ⟨quotient_reductive (M_reductive a) f hf,?_⟩
  rw [component_image_eq f hf,kPointsPullHom_comp,← Subgroup.map_map]
  have hI : ((identityComponentIdeal k (A ⧸ J)).comap (Ideal.Quotient.mk J)).IsHopfIdeal k :=
    isHopfIdeal_closureIdentityIdeal (M a)
  rw [← comap_points J (identityComponentIdeal k (A ⧸ J))]
  suffices h : V (closureIdentityIdeal (M a)) = K a by rw [← h]; rfl
  ext x
  rw [mem_killSubgroup_iff,M_identity]
  exact (mem_killSubgroup_iff _ _).symm.trans
    (SetLike.ext_iff.mp (killSubgroup_vanishingIdeal_eq (K_closed a)) x)

/-- Both quotients have reductive algebraic models. The image of K is
the whole identity component and the image of the lift is a complement.
This statement makes no identification of K with its image modulo C. -/
theorem quotient_models (ha : a ≠ 0) (J : Subgroup N) (hj : J = U a ∨ J = C a) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] A), Function.Surjective (pull π) ∧
      (pull π).ker = J ∧ kerIdeal π = I J ∧ IsReductive k (Spec[k] B) ∧
      V (identityComponentIdeal k B) = (K a).map (pull π) ∧
      orderOf (pull π (lift a)) = 2 ∧
      IsCompl ((K a).map (pull π)) (zpowers (pull π (lift a))) ∧
      (¬ ∃ s : WithConv (B →ₐ[k] k) →* N, Function.RightInverse s (pull π)) ∧
      (let f := (pull π).comp (M a).subtype
       Function.Surjective f ∧ f.ker.map (M a).subtype = M a ⊓ J ∧
         ¬ ∃ s : WithConv (B →ₐ[k] k) →* (M a), Function.RightInverse s f) ∧
      (J = U a → IsEmpty (M a ≃* WithConv (B →ₐ[k] k))) := by
  have : J.Normal := by rcases hj with rfl|rfl <;> infer_instance
  have hz : IsZariskiClosedPoints J := by
    rcases hj with rfl|rfl
    · exact U_closed a
    exact C_closed a
  obtain ⟨B,_,_,_,_,π,hs,hk,hi⟩ := SmoothQuotient.exists_quotient J hz
  have h : U a ≤ (pull π).ker ∧ (pull π).ker ≤ C a := by
    rw [hk]
    rcases hj with rfl|rfl <;> simp [U_le_C a]
  obtain ⟨hr,he⟩ := quotient_component a π hs h.1
  obtain ⟨hres,hker,hns⟩ := nonsplit_restriction a _ h.1 h.2 ha hs
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,hk,hi,hr,he,
    quotient_order a _ h.1 h.2, quotient_split a _ h.1 h.2 hs,nonsplit a _ h.1 h.2 ha,
    ⟨hres,hker.trans (congrArg (M a ⊓ ·) hk),hns⟩,
    fun e => no_isomorphism a _ (hk.trans e) ha hs⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

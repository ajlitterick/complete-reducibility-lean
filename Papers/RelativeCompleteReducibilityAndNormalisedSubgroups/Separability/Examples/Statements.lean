import AlgGroups.Structure.Lie.Separability.GeneralLinear
import AlgGroups.Structure.RootDatum.ToralComponent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.ProjectiveCentraliser

/-! # Gruchot–Litterick–Röhrle, Remarks 5.2 and 5.3

Use GL₂ modulo its centre as a presentation of PGL₂. The involution
representing the nontrivial coset of the normaliser inverts the torus.
Its differential acts as the identity in characteristic two. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

open PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CharP k 2] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [IsDomain B]
variable {q : B →ₐc[k] GLHopf k (Fin 2)} (hq : IsCentreQuotient q)
local notation "D" => glTorusIdeal k 2
local notation "I" => pushIdeal (k := k) (B := B) q D
local notation "T" => killSubgroup (k := k) I
local notation "N" => normaliserPoints k I
local notation "J" => vanishingIdeal k B N
local notation "π" => kPointsPullHom (k := k) q
local notation "A" => B ⧸ J
local notation "Pt" => WithConv (A →ₐ[k] k)

include hq

/-- **Journal Remark 5.2**. A separable subgroup of GL₂ with
nonseparable image in PGL₂. -/
theorem remark_5_2 :
    IsMaxTorusIdeal k B I ∧ IsSeparablePts (normaliserPoints k D) ∧
    (normaliserPoints k D).map π = N ∧ ¬ IsSeparablePts N :=
  ⟨maximal hq,gl_separable _,(normaliser_eq_map hq).symm,
    not_separable N (centralizer_bot hq) (lie_line hq) (lie_trivial hq)⟩

/-- **Journal Remark 5.3**. The normaliser is reductive and disconnected,
with toral identity component, trivial centre and trivial action on its
own one-dimensional Lie algebra. It is not separable in itself. -/
theorem remark_5_3 :
    IsReductive k (Spec[k] A) ∧ ¬ ConnectedSpace (PrimeSpectrum A) ∧
    closureIdentityIdeal N = I ∧ IsMaxTorusIdeal k B I ∧ algDim (B ⧸ I) = 1 ∧
    (∃ s ∈ N, s ∉ T ∧ s * s = 1 ∧ (∀ t ∈ T, s * t * s⁻¹ = t⁻¹) ∧
      ∀ g ∈ N, g ∈ T ∨ g * s ∈ T) ∧ VeryGoodCharacteristic k A ∧ center Pt = ⊥ ∧
    Module.finrank k (PointDerivation k A) = 1 ∧ lieFixed (⊤ : Subgroup Pt) = ⊤ ∧
    ¬ IsSeparablePts (⊤ : Subgroup Pt) := by
  have hr := hq.isReductive (glHopf_isReductive k 2)
  have ht := maximal hq
  have hred := MaxTorusNormaliser.normaliser_reductive hr I ht
  have he : (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)).range = N := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (mem_killSubgroup_iff (normaliserIdeal k B I) _).mpr fun a ha =>
        killsIdeal_kPointsPullHom_mk J y a (fun z hz =>
          (mem_killSubgroup_iff (normaliserIdeal k B I) z).mp hz a ha)
    · exact fun hx => exists_kPointsPullHom_mk_eq J (fun _ ha => ha x hx)
  have hz := centre_trivial J N he (centralizer_bot hq)
  have hd : Module.finrank k (PointDerivation k A) = 1 :=
    (pointDerivationQuotEquiv (k := k) J).finrank_eq.trans (lie_line hq)
  have hf := fixes_self J N he (lie_trivial hq)
  exact ⟨hred,MaxTorusNormaliser.disconnected hr I ht (swap_mem hq) (swap_not_mem hq),
    MaxTorusNormaliser.component_eq_torus hr I ht,ht,torus_dim hq,
    ⟨π (PGLTwo.swap k),swap_mem hq,swap_not_mem hq,by rw [← map_mul,swap_sq,map_one],
      fun _ hx => inverts hq hx, fun _ hx => two_cosets hq hx⟩,
    very_good_of_torus_component hred (MaxTorusNormaliser.component_toral hr I ht),hz,hd,hf,
    not_separable_self J hz hd hf⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Kempf.RationalPullback
import AlgGroups.Structure.Lie.AdjointTuples
import AlgGroups.Structure.Subgroups.NondegenerateKernel
import AlgGroups.Structure.Subgroups.ToralKernel

/-! # Nondegeneracy of the adjoint action twisted by a component representation -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme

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

omit [_root_.IsReduced B] in
theorem linHom_adjoint_component_action (hs : ∀ g ∈ V J, σ g = 1)
    (g : Q₀) (f : U →ₗ[k] L) (x : U) :
    (((ρ).comp (inc J)) g f) x = Ad (inc J g) (f x) := by
  change (ρ (inc J g) f) x = _
  rw [Representation.linHom_apply,← map_inv,hs _ ((inc_range J).le ⟨_,rfl⟩)]
  rfl

private theorem component_toral [Nontrivial U]
    (hB : IsReductive k (Spec[k] B)) (hρ : IsRational ρ)
    (hs : ∀ g ∈ V J, σ g = 1) :
    IsTorusIdeal k (B ⧸ J) (closureIdentityIdeal ((ρ).comp (inc J)).ker) := by
  have hred := isReductive_quotient_identityComponentIdeal hB
  have hrat := hρ.comp_pull (mkH J)
  refine nondegenerate_of_central_kernel_cochars (k := k) (B := B ⧸ J)
    («V» := U →ₗ[k] L) hred ((ρ).comp (inc J)) hrat ?_
  intro c hc s
  let d := cocharPush (mkH J) c
  have hd (t : kˣ) : cocharEval d t = inc J (cocharEval c t) :=
    push_eval _ c t
  have hfix (y : L) (t : kˣ) : Ad (cocharEval d t) y = y := by
    obtain ⟨x,hx⟩ := exists_ne (0 : U)
    obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one k hx
    let f := ℓ.smulRight y
    have he : f x = y := by simp [f,hℓ]
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hc t) f) x
    rw [linHom_adjoint_component_action σ hs,one_apply_eq_self,he,← hd] at h
    exact h
  have hle : dynamicLeviIdeal k B d ≤ J :=
    dynamicLeviIdeal_le_of_pointDerivationKill_le J d
      (cocharFactorsThrough_identityComponentIdeal' d)
      (fun y _ => (VectorOrbit.fixed_ad_iff d y).mp (hfix y))
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply kPointsPullHom_mk_injective J
  rw [map_mul,map_mul,← hd]
  exact ((killsIdeal_dynamicLeviIdeal_iff_commute d _).mp
    (fun a ha => killsIdeal_kPointsPullHom_mk J g a (hle ha)) s).symm

theorem linHom_adjoint_toral_kernel [Nontrivial U] (hB : IsReductive k (Spec[k] B)) (hρ : IsRational ρ)
    (hs : ∀ g ∈ V J, σ g = 1) :
    IsTorusIdeal k B (closureIdentityIdeal (ρ).ker) := by
  have h := component_toral σ hB hρ hs
  refine nondegenerate_of_uni_kernel hB _ hρ ?_
  intro c g hg hk
  let I := dynamicUnipotentIdeal k B c
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp (isDomain_dynamicUnipotent _)
  have hle : J ≤ I := identityComponentIdeal_le_of_isPrime _
  have hg₀ : g ∈ V J := (mem_killSubgroup_iff _ _).mpr fun a ha =>
    (killsIdeal_unipotent_iff k g).mpr hg a (hle ha)
  obtain ⟨z,rfl⟩ := (inc_range (k := k) J).ge hg₀
  rw [uni_inc_iff J c (cocharFactorsThrough_identityComponentIdeal' c)] at hg
  rw [uni_kernel h _ hg (MonoidHom.mem_ker.mpr hk),map_one]

end AlgebraicGeometry.GroupScheme

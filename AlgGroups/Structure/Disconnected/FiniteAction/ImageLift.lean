import AlgGroups.Structure.Borel.UnipotentKernel
import AlgGroups.Structure.Disconnected.ComponentIndex
import AlgGroups.Structure.Disconnected.ComponentMaps
import AlgGroups.Structure.Disconnected.FiniteAction.Image
import AlgGroups.Structure.Disconnected.FiniteAction.Nilpotent
import AlgGroups.Structure.Disconnected.FiniteAction.Reductive
import AlgGroups.Structure.Morphisms.ReducedImage

/-! # Lifting stable representatives from the reductive image -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme

variable {Γ : Type v} [Group Γ]
  {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => pull (mkH I)
local notation "H" => killSubgroup (k := k) (identityComponentIdeal k A)

/-- The maximal torus input for the connected reductive subgroup
embedded by a given representation. -/
def StableTori (σ : FiniteOrbitAction Γ (Pt B)) : Prop :=
  ∀ {D : Type u} [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D] [IsDomain D]
    (m : B →ₐc[k] D), Function.Surjective m → IsReductive k (Spec[k] D) →
      σ.Stable (pull m).range →
        ∃ (I : Ideal D) (_ : I.IsHopfIdeal k), IsMaxTorusIdeal k D I ∧ σ.Stable ((V I).map (pull m))

variable {ρ : FiniteOrbitAction Γ (WithConv (A →ₐ[k] k))}
  {σ : FiniteOrbitAction Γ (WithConv (B →ₐ[k] k))}

omit [Algebra.FiniteType k B] in
private theorem reps_image {D : Type u} [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] [_root_.IsReduced D]
    (τ : FiniteOrbitAction Γ (Pt D))
    (q : B →ₐc[k] D) (hs : Function.Surjective q)
    (he : ∀ γ x, pull q (τ.act γ x) = σ.act γ (pull q x))
    (hr : IsReductive k (Spec[k] (D ⧸ identityComponentIdeal k D)))
    (hc : τ.Stable (V (identityComponentIdeal k D))) (ht : StableTori σ) :
    τ.HasStableReps (V (identityComponentIdeal k D)) := by
  let P := identityComponentIdeal k D
  let m := (mkH P).comp q
  have hm : Function.Surjective m := (Ideal.Quotient.mk_surjective).comp hs
  have heq : pull m = (pull q).comp (inc P) := kPointsPullHom_comp _ _
  have hstable : σ.Stable (pull m).range := by
    rw [heq,MonoidHom.range_comp,inc_range]
    exact hc.map he
  obtain ⟨I,_,hI,hJ⟩ := ht m hm hr hstable
  apply stable_reps_of_torus τ hr I hI
  rw [heq,← Subgroup.map_map] at hJ
  have hi : Function.Injective (pull q) := by
    intro x y h
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    obtain ⟨a,rfl⟩ := hs b
    exact congrArg (fun z : Pt B => z.ofConv a) h
  simpa only [comap_map_eq_self_of_injective hi] using hJ.comap he

set_option maxHeartbeats 500000 in
theorem lift_reps (hc : ρ.Stable H) (ht : StableTori σ)
    (j : B →ₐc[k] A) (hj : Function.Surjective j)
    (f : B →ₐc[k] A) (he : ∀ γ x, pull f (ρ.act γ x) = σ.act γ (pull f x))
    (hr : IsReductive k (Spec[k] (B ⧸ closureIdentityIdeal (pull f).range)))
    (hu : ∀ x ∈ (pull f).ker, IsUnipotentPoint (pull j x)) : ρ.HasStableReps H := by
  let J := vanishingIdeal k B (pull f).range
  let P := identityComponentIdeal k (B ⧸ J)
  obtain ⟨q,hs,hq⟩ := image_projection f
  have hj' : σ.Stable (inc J).range := by
    intro γ y hy
    obtain ⟨z,rfl⟩ := hy
    obtain ⟨x,rfl⟩ := hs z
    change σ.act γ (((inc J).comp (pull q)) x) ∈ _
    rw [hq,← he]
    exact ⟨pull q (ρ.act γ x),congrArg (fun g => g (ρ.act γ x)) hq⟩
  obtain ⟨τ,ht'⟩ := σ.exists_induced (inc J) (kPointsPullHom_mk_injective J) hj'
  have heq : ∀ γ x, pull q (ρ.act γ x) = τ.act γ (pull q x) := by
    intro γ x
    apply kPointsPullHom_mk_injective J
    rw [ht',← MonoidHom.comp_apply (inc J) (pull q),← MonoidHom.comp_apply (inc J) (pull q),hq,he]
  have h' := component_image_eq q hs
  have hc' : τ.Stable (V P) := h'.symm ▸ hc.map heq
  have hr' : IsReductive k (Spec[k] ((B ⧸ J) ⧸ P)) := by
    obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) J P
    exact isReductive_of_bialgEquiv e.symm hr
  have hu' : ∀ x ∈ (pull q).ker, IsUnipotentPoint (pull j x) := by
    intro x hx
    apply hu
    rw [MonoidHom.mem_ker,← hq,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]
  have : (H).Normal := normal_killSubgroup_identityComponentIdeal
  have : (H).FiniteIndex := ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
  obtain ⟨_,hp⟩ := unipotent_kernel j hj q hu'
  refine FiniteOrbitAction.preimage_reps (pull q) hs heq hc ?_ hp
  rw [← h']
  exact reps_image τ (mkH J) Ideal.Quotient.mk_surjective ht' hr' hc' ht

end AlgebraicGeometry.GroupScheme

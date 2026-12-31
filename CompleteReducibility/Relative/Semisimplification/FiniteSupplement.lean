import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import AlgGroups.Foundations.Hopf.ScalarTower
import AlgGroups.Structure.Disconnected.ComponentMaps
import AlgGroups.Structure.Rationality.FiniteField
import AlgGroups.Structure.Tori.RegularMatrix.StableTorus
import CompleteReducibility.Relative.Semisimplification.StableRepresentatives

/-! # Galois-stable finite representatives for the geometric components

Pass to the relative perfect closure inside the fixed algebraic closure.
This preserves the group of field automorphisms used in descent.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

private theorem fixes_perfect (γ : k ≃ₐ[F] k) (x : perfectClosure F k) :
    γ x.val = x.val := by
  have := expChar_of_injective_algebraMap (algebraMap F k).injective (ringExpChar F)
  obtain ⟨n,y,hy⟩ := (mem_perfectClosure_iff_pow_mem (ringExpChar F)).mp x.property
  apply iterateFrobenius_inj k (ringExpChar F) n
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← hy,γ.commutes]

variable [IsAlgClosed k] [Algebra.IsAlgebraic F k] (A : Type u) [CommRing A] [HopfAlgebra F A]
  [Algebra.FiniteType F A] [_root_.IsReduced (k ⊗[F] A)]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

theorem brion_perfect [PerfectField F] :
    (twistAction F k A).HasStableReps (V (identityComponentIdeal k (k ⊗[F] A))) := by
  cases finite_or_infinite F with
  | inl h =>
    have : (V (identityComponentIdeal k (k ⊗[F] A))).FiniteIndex :=
      ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
    exact finite_base_reps _
  | inr h => exact reps_of_stable_tori StableTorus.stable_tori

theorem brion_stable :
    (twistAction F k A).HasStableReps (V (identityComponentIdeal k Gr)) := by
  let P := perfectClosure F k
  let B := P ⊗[F] A
  let e := towerEquiv F P k A
  have : Algebra.IsAlgebraic P k := Algebra.IsAlgebraic.tower_top (K := F) P
  have : _root_.IsReduced (k ⊗[P] B) := isReduced_of_injective
    e.symm.toAlgEquiv.toRingEquiv.toRingHom e.symm.injective
  obtain ⟨S,hS,hs,hcov⟩ := brion_perfect (F := P) (k := k) B
  let f := pull e.toBialgHom
  have hf : Function.Surjective f := by
    intro y
    refine ⟨pull e.symm.toBialgHom y,WithConv.ofConv_injective (AlgHom.ext fun a => ?_)⟩
    exact congrArg y.ofConv (e.symm_apply_apply a)
  refine ⟨S.map f,Set.finite_coe_iff.mpr ((Set.toFinite (S : Set (Pt (k ⊗[P] B)))).image f),?_,?_⟩
  · rintro γ _ ⟨x,hx,rfl⟩
    let δ : k ≃ₐ[P] k := AlgEquiv.ofCommutes γ.toRingEquiv (fixes_perfect γ)
    refine ⟨_,hs δ x hx,(extPts F k A k).injective (WithConv.ofConv_injective
      (AlgHom.ext fun a => ?_))⟩
    rw [extPts_apply,extPts_apply,twistAction_act,twistAction_act,twist_apply]
    change (twist δ x).ofConv (e (1 ⊗ₜ[F] a)) = γ (x.ofConv (e (1 ⊗ₜ[F] a)))
    rw [towerEquiv_tmul,twist_apply]
    rfl
  · intro g
    obtain ⟨x,rfl⟩ := hf g
    obtain ⟨s,hs,h⟩ := hcov x
    refine ⟨f s,⟨s,hs,rfl⟩,?_⟩
    rw [← map_inv,← map_mul,component_image_eq e.toBialgHom hf]
    exact ⟨_,h,rfl⟩

end AlgebraicGeometry.GroupScheme

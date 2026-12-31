import AlgGroups.Structure.Dynamic.NormaliserLimits
import AlgGroups.Structure.Lie.CocharacterDifferential
import AlgGroups.Structure.Lie.Separability.FixedDimensions

/-! # Lifting a central differential equivariantly

The unipotent correction is made inside a connected subgroup. Its
Lie algebra is identified with the subspace on which semisimplicity
is given, even if the ambient group is disconnected.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.LieCorrection
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" j:max => kPointsPullHom (k := k) j
local notation:max "L" R:max => PointDerivation k R
local notation "X" => MonoidHom.range (pull f)
local notation "F" => PointDerivation.map f

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
  [Algebra.FiniteType k B] [IsDomain B] in
include hf in
theorem differential_injective : Function.Injective F := by
  intro D E h
  ext b
  obtain ⟨a,rfl⟩ := hf b
  exact congrArg (fun x : L A => x a) h

variable (c d : Cocharacter k (Spec[k] B))
local notation "λ₀" => cocharPush f c
local notation "D" => cocharDer k d

include hf in
theorem centralised_by_levi
    (hfix : ∀ e : B ≃ₐc[k] B,
      (∀ t, pull e.toBialgHom (cocharEval c t) = cocharEval c t) →
        ∀ t, pull e.toBialgHom (cocharEval d t) = cocharEval d t)
    {g : Pt A} (hn : g ∈ normalizer (X : Set (Pt A))) (hl : g ∈ leviSubgroup k k λ₀) :
    Ad g (F D) = F D := by
  obtain ⟨e,he⟩ := normaliser_restriction f hf hn
  have h (t : kˣ) : pull e.toBialgHom (cocharEval c t) = cocharEval c t := by
    apply pull_injective_of_surjective f hf
    rw [he,kPointsPullHom_cocharEval_map]
    exact mul_inv_eq_iff_eq_mul.mpr ((mem_leviSubgroup_iff_commute _ _).mp hl t).symm
  rw [← cocharDer_push]
  apply Ad_cocharDer_eq_of_commute
  intro t
  have h' := he (cocharEval d t)
  rw [hfix e h,kPointsPullHom_cocharEval_map] at h'
  exact mul_inv_eq_iff_eq_mul.mp h'.symm

include hf in
theorem lift_central_differential (K : Ideal A)
    (hr : LinearMap.range F = pointDerivationKill (k := k) K)
    (H : Subgroup (Pt A)) (hn : H ≤ normalizer (X : Set (Pt A)))
    (hX : IsZariskiClosedPoints X)
    (hp : H ≤ parSubgroup k k λ₀) (ha : AdStable H (pointDerivationKill K))
    (hs : IsSemisimpleAd K H)
    (hd : D ∈ dynWeightSpace c 0)
    (hfix : ∀ e : B ≃ₐc[k] B,
      (∀ t, pull e.toBialgHom (cocharEval c t) = cocharEval c t) →
        ∀ t, pull e.toBialgHom (cocharEval d t) = cocharEval d t) :
    ∃ E : L B, (∀ i ≤ 0, pdWeightProj c i E = 0) ∧ F (D + E) ∈ lieFixed H := by
  have hc (t : kˣ) : cocharEval λ₀ t ∈ X :=
    ⟨_,kPointsPullHom_cocharEval_map f c t⟩
  have hd' : F D ∈ dynWeightSpace λ₀ 0 := by
    rw [mem_dynWeightSpace_iff]
    exact (pdWeightProj_map f c _ D).symm.trans
      (congrArg F ((mem_dynWeightSpace_iff c 0 _).mp hd))
  have h₀ : F D ∈ lieFixed (limitImage λ₀ H) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := (mem_limitImage_iff λ₀ hp _).mp hg
    have ht := limit_in_normaliser_coset hX λ₀ hc (hn hx) (hp hx)
    have h' := mul_mem (hn hx) (inv_mem (le_normalizer ht))
    rw [mul_inv_rev,inv_inv,mul_inv_cancel_left] at h'
    exact centralised_by_levi f hf c d hfix h' (limitMapPoints_mem_leviSubgroup _ _)
  obtain ⟨z,⟨⟨hz,hh⟩,hzl⟩,he⟩ := lift_fixed_grade λ₀ K H ha hp hs 0 (F D)
    (hr.le ⟨D,rfl⟩) h₀ (fun j hj => by rw [pdWeightProj_of_mem_dynWeightSpace hd',ite_eq_right hj.ne])
  obtain ⟨v,rfl⟩ := hr.ge hz
  refine ⟨v - D,?_,by rwa [add_sub_cancel]⟩
  intro i hi
  apply differential_injective f hf
  rw [map_zero,pdWeightProj_map,map_sub,map_sub,sub_eq_zero]
  rcases hi.eq_or_lt with rfl|hi
  · exact he
  exact (hzl i hi).trans (by rw [pdWeightProj_of_mem_dynWeightSpace hd',ite_eq_right hi.ne])

end AlgebraicGeometry.GroupScheme.LieCorrection

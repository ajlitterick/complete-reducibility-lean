import AlgGroups.Structure.GIT.GenericTuple
import AlgGroups.Structure.GIT.TuplePolynomials
import ReductiveReps.GIT.TupleOrbits.Limit
import ReductiveReps.GIT.VectorOrbitCriterion

/-! # A linear action detecting the parabolics containing H

Use a generic finite tuple and the finite-dimensional space of translates
of its coordinate functions. The nonnegative weights describe the cone
on which the orbit-boundary test is applicable.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

open VectorOrbit DisconnectedKempf

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- The nonnegative weights recover precisely the required incidence
with the ambient parabolic. -/
def DetectsParabolics (f : A →ₐc[k] B) (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    {V : Type u} [AddCommGroup V] [Module k V] (ρ : Representation k (Pt B) V)
    (v : V) : Prop :=
  ∀ c : Cocharacter k (Spec[k] B),
    WeightGE ρ c 0 v ↔ H ≤ dynamicParabolic k A (cocharPush f c)

variable [IsAlgClosed k]

theorem exists_detects_parabolics [Algebra.FiniteType k A] (f : A →ₐc[k] B)
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
      (ρ : Representation k (Pt B) V) (v : V), IsRational ρ ∧ DetectsParabolics f H ρ v := by
  obtain ⟨n,w,_,_,hw⟩ := exists_genericTuple H
  let z := fun i => (Spec.mapMulEquiv (R := k) (S := A) (T := k)).symm (w i)
  obtain ⟨V,_,_,_,ρ,ev,S,hρ,he,hr,hS,hcoord⟩ :=
    exists_rationalRep_coordinates (k := k) (A := A) (Q := Fin n)
  refine ⟨V,inferInstance,inferInstance,inferInstance,MonoidHom.comp ρ (pull f),ev z, RelativeOrbit.rational_restrict f hρ, fun c => ?_⟩
  have hiff : H ≤ dynamicParabolic k A (cocharPush f c) ↔
      ∀ i, z i ∈ parSubgroup k k (cocharPush f c) := by
    rw [← hw.same_parabolics, tupleSubgroup_le_iff]
    exact forall_congr' fun i => by
      rw [← mem_dynamicParabolic_mapMulEquiv_iff, show Spec.mapMulEquiv (z i) = w i from
        Spec.mapMulEquiv.apply_symm_apply _]
  rw [hiff]
  constructor
  · intro hg i
    apply mem_parSubgroup_of_forall_polynomial _ _ S hS
    intro a ha
    obtain ⟨l,hl⟩ := hcoord i a ha
    obtain ⟨q,hq⟩ := hg l
    refine ⟨q,fun t => ?_⟩
    have h := hq t
    rw [zpow_zero,one_mul] at h
    rw [← h]
    change _ = l (ρ (pull f _) (ev z))
    rw [he,hl,kPointsPullHom_cocharEval]
    rfl
  · intro hg l
    obtain ⟨q,hq,_⟩ := exists_polynomial_tupleFun _ (hr l) z hg
    refine ⟨q,fun t => ?_⟩
    rw [zpow_zero,one_mul,← hq]
    change l (ρ (pull f _) (ev z)) = _
    rw [he,kPointsPullHom_cocharEval]

variable {V : Type u} [AddCommGroup V] [Module k V]
  {ρ : Representation k (WithConv (B →ₐ[k] k)) V} {v : V}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))} {f : A →ₐc[k] B}

theorem DetectsParabolics.fixed_iff (h : DetectsParabolics f H ρ v)
    (c : Cocharacter k (Spec[k] B)) :
    (∀ t : kˣ, ρ (cocharEval (k := k) c t) v = v) ↔ H ≤ dynamicLevi k A (cocharPush f c) := by
  have he : cocharPush f c.neg = (cocharPush f c).neg :=
    cochar_ext_eval fun t => by rw [← kPointsPullHom_cocharEval, cocharEval_neg,
      map_inv, kPointsPullHom_cocharEval, cocharEval_neg]
  rw [← dynamicParabolic_inter_neg, le_inf_iff, ← he, ← h, ← h]
  constructor
  · intro hx
    constructor
    · exact fun l => ⟨Polynomial.C (l v),fun t => by rw [hx,zpow_zero,one_mul,Polynomial.eval_C]⟩
    · intro l
      refine ⟨Polynomial.C (l v),fun t => ?_⟩
      rw [cocharEval_neg, ← cocharEval_inv, hx, zpow_zero,one_mul,Polynomial.eval_C]
  · exact fun h' => fixed_of_opposite h'.1 h'.2

end AlgebraicGeometry.GroupScheme

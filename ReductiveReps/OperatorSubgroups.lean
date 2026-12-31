import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Subgroups.ClosedPoints
import ReductiveReps.HighestWeight.Restricted
import ReductiveReps.OperatorAlgebra

/-! # Operator subgroups and limits of their actions -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "G" => WithConv (A →ₐ[k] k)
local notation "ev" => Spec.mapMulEquiv (R := k) (S := A) (T := k)

omit [Algebra.FiniteType k A] [IsAlgClosed k] in
/-- Any linear functional on the space of operators gives a regular
function on a rational representation. -/
theorem IsRational.operator_coeff (hρ : IsRational ρ)
    (ℓ : Module.Dual k (Module.End k W)) :
    ∃ a : A, ∀ g, ℓ (ρ g) = g.ofConv a := by
  have ht : IsRational (Representation.trivial k G W) := fun f w =>
    ⟨algebraMap k A (f w),fun g => (g.ofConv.commutes _).symm⟩
  obtain ⟨a,ha⟩ := (ht.linHom hρ) ℓ (1 : Module.End k W)
  exact ⟨a,fun g => ha g⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
theorem IsRational.operatorSubgroup_closed (hρ : IsRational ρ) (Y : Subgroup G) :
    IsZariskiClosedPoints (ρ.operatorSubgroup Y) := by
  let I := vanishingIdeal k A (ρ.operatorSubgroup Y)
  let S := (ρ.operatorAlgebra Y).toSubmodule
  have h (x : G) (hx : x ∈ killSubgroup (k := k) I) : ρ x ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero S,← Module.forall_dual_apply_eq_zero_iff k]
    intro ℓ
    obtain ⟨a,ha⟩ := hρ.operator_coeff (ℓ.comp S.mkQ)
    change (ℓ.comp S.mkQ) (ρ x) = 0
    rw [ha]
    apply (mem_killSubgroup_iff _ _).mp hx
    refine (mem_vanishingIdeal_iff _ _ _ _).mpr fun y hy => ?_
    rw [← ha,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr hy.1,map_zero]
  intro x hx
  have hx' := (mem_killSubgroup_iff I x).mpr hx
  exact ⟨h x hx',h _ (inv_mem hx')⟩

omit [Algebra.FiniteType k A] in
/-- If the image centralises the cocharacter, the limit has the same action. -/
theorem IsRational.eq_limit_of_commute (hρ : IsRational ρ)
    (c : Cocharacter k (Spec[k] A)) {x : G} (hx : x ∈ parSubgroup k k c)
    (hc : ∀ t, ρ (cocharEval c t) * ρ x = ρ x * ρ (cocharEval c t)) :
    ρ (limitMapPoints c ⟨x,hx⟩) = ρ x := by
  apply LinearMap.ext
  intro v
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff k]
  intro ℓ
  obtain ⟨a,ha⟩ := hρ ℓ v
  rw [map_sub,sub_eq_zero,ha,ha,limitMapPoints_ofConv_apply,← orbitHom_coeff]
  have he : (orbitHom k k c x).ofConv a = AddMonoidAlgebra.single 0 (x.ofConv a) := by
    refine sub_eq_zero.mp (eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_)
    rw [map_sub,sub_eq_zero,laurentEvalT_single,zpow_zero,one_smul,
      ← convPost_ofConv_apply,convPost_laurentEvalT_orbitHom,← ha,← ha,map_mul,map_mul,hc]
    rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  rw [he,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same]

end AlgebraicGeometry.GroupScheme

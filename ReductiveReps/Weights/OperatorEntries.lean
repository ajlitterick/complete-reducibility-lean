import AlgGroups.Structure.Dynamic.MatrixEntries
import AlgGroups.Structure.Dynamic.Pushforward
import ReductiveReps.OperatorAlgebra
import ReductiveReps.Weights.Linearise

/-! # Parabolic membership for the matrices in the operator algebra

An entry of the conjugated matrix is linear in the operator. Polynomial
extension in the cocharacter parameter therefore passes from Y to the
whole operator algebra. Use both an operator and its inverse to obtain
membership in the parabolic of GL. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj Matrix
universe u v
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    {W : Type v} [AddCommGroup W] [Module k W] {m : ℕ}
local notation:max "Pt" => WithConv (A →ₐ[k] k)
local notation:max "B" => GLHopf k (Fin m)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem eval_orbit_entry
    (ρ : Representation k Pt W) (b : Module.Basis (Fin m) k W)
    (f : B →ₐc[k] A) (he : ∀ g v, b.equivFun (ρ g v) = stdRep f g (b.equivFun v))
    (c : Cocharacter k (Spec[k] A)) (x : Pt) (t : kˣ) (i j : Fin m) :
    laurentEvalT k t ((orbitHom k k c x).ofConv (f (glX k (Fin m) i j))) =
      LinearMap.toMatrix b b
        (ρ (cocharEval c t) * ρ x * ρ (cocharEval c t)⁻¹) i j := by
  have hm (g) : LinearMap.toMatrix b b (ρ g) = (GLHopf.pointsEquiv k k (Fin m) (pull f g)).val := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨w,rfl⟩ := b.equivFun.surjective v
    rw [b.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
    have h := he g w
    rw [stdRep_eq_mulVec] at h
    exact h
  rw [← convPost_ofConv_apply,convPost_laurentEvalT_orbitHom,← map_mul,← map_mul,hm]
  rfl

private theorem operator_entry
    (ρ : Representation k Pt W) (b : Module.Basis (Fin m) k W)
    (f : B →ₐc[k] A) (he : ∀ g v, b.equivFun (ρ g v) = stdRep f g (b.equivFun v))
    (c : Cocharacter k (Spec[k] A)) {Y : Subgroup Pt} (hy : Y ≤ parSubgroup k k c)
    {x : Pt} (hx : ρ x ∈ ρ.operatorAlgebra Y) (i j : Fin m) :
    ∃ p, polyT k k p =
      (orbitHom k k (cocharPush f c) (pull f x)).ofConv (glX k (Fin m) i j) := by
  let P (X : Module.End k W) := ∃ p, ∀ t,
    laurentEvalT k t (polyT k k p) =
    LinearMap.toMatrix b b (ρ (cocharEval c t) * X * ρ (cocharEval c t)⁻¹) i j
  have hp : P (ρ x) := by
    refine ρ.operatorAlgebra_induction Y (P := P) hx ?_ ?_ ?_
    · intro y h
      obtain ⟨ψ,hψ⟩ := hy h
      refine ⟨ψ.ofConv (f (glX k (Fin m) i j)),fun t => ?_⟩
      rw [← convPost_ofConv_apply,hψ]
      exact eval_orbit_entry ρ b f he c y t i j
    · rintro X Z ⟨p,hp⟩ ⟨q,hq⟩
      refine ⟨p + q,fun t => ?_⟩
      rw [map_add,map_add,hp,hq,mul_add,add_mul,map_add,Matrix.add_apply]
    · rintro a X ⟨p,hp⟩
      refine ⟨a • p,fun t => ?_⟩
      rw [map_smul,map_smul,hp,mul_smul_comm,smul_mul_assoc,map_smul,Matrix.smul_apply]
  obtain ⟨p,hp⟩ := hp
  refine ⟨p,sub_eq_zero.mp (eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_)⟩
  have h := orbitHom_pointsPullHom_of_bialgHom f c _ (cocharAlg_cocharPush f c) k x
  change orbitHom k k (cocharPush f c) (pull f x) = _ at h
  rw [map_sub,sub_eq_zero,h,hp,← eval_orbit_entry ρ b f he c x t i j]
  rfl

theorem operatorSubgroup_mem_parabolic_image
    (ρ : Representation k Pt W) (b : Module.Basis (Fin m) k W)
    (f : B →ₐc[k] A) (he : ∀ g v, b.equivFun (ρ g v) = stdRep f g (b.equivFun v))
    (c : Cocharacter k (Spec[k] A)) {Y : Subgroup Pt} (hy : Y ≤ parSubgroup k k c)
    {x : Pt} (hx : x ∈ ρ.operatorSubgroup Y) :
    pull f x ∈ parSubgroup k k (cocharPush f c) := by
  refine mem_parSubgroup_of_poly_entries _ _ (operator_entry ρ b f he c hy hx.1) ?_
  rw [← map_inv]
  exact operator_entry ρ b f he c hy hx.2

end AlgebraicGeometry.GroupScheme

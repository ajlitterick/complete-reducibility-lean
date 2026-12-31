import AlgGroups.Structure.Lie.Separability.Basic
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Tangent

/-! # The nonsplit scalar line in Lie(SL₂) when p = 2 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "q" => Bialgebra.Quotient.mkBialgHom (R := k) S
local notation "M" => Matrix (Fin 2) (Fin 2) k

open StableTorus
local notation "L" => PointDerivation k A

/-- The scalar line is pointwise fixed. Any invariant complement would
contain every adjoint difference, including a linear combination equal
to a nonzero vector on that line. -/
theorem nonsplit_scalar :
    ∃ (z : L) (s : k), s ≠ 0 ∧ tangent q z = s • (1 : M) ∧
      AdStable (⊤ : Subgroup Pt) (k ∙ z) ∧
      ¬ ∃ U : Submodule k L, Disjoint (k ∙ z) U ∧ (k ∙ z) ⊔ U = ⊤ ∧ AdStable ⊤ U := by
  obtain ⟨g,h,x,r,s,hs,he⟩ := scalar_tangent (k := k)
  let z := (Ad g x - x) - r • (Ad h x - x)
  have hz : z ≠ 0 := by
    intro hzero
    change tangent q z = _ at he
    rw [hzero,map_zero] at he
    exact hs (by simpa using congrArg (fun m : M => m 0 0) he.symm)
  have hfix (a : Pt) : Ad a z = z := by
    apply tangent_inj q (Ideal.Quotient.mk_surjective)
    rw [tangent_ad,act_fixed,show tangent q z = _ from he,mul_smul_comm,smul_mul_assoc,
      mul_one,one_mul]
  have hf (a : Pt) (v : L) (hv : v ∈ k ∙ z) : Ad a v = v := by
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,hfix]
  refine ⟨z,s,hs,he,fun a _ v hv => (hf a v hv).symm ▸ hv,?_⟩
  rintro ⟨U,hd,hu,ha⟩
  have hm (a : Pt) : Ad a x - x ∈ U := by
    obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp
      (show x ∈ (k ∙ z) ⊔ U by rw [hu];trivial)
    rw [← e,map_add,hf _ _ hv,add_sub_add_left_eq_sub]
    exact U.sub_mem (ha _ (mem_top a) _ hw) hw
  exact hz (Submodule.disjoint_def.mp hd z (Submodule.mem_span_singleton_self z)
    (U.sub_mem (hm g) (U.smul_mem r (hm h))))

theorem lie_not_semisimple : ¬ IsSemisimpleAd (⊥ : Ideal A) (⊤ : Subgroup Pt) := by
  intro h
  obtain ⟨z,_,_,_,hz,hn⟩ := nonsplit_scalar (k := k)
  have he : pointDerivationKill (k := k) (⊥ : Ideal A) = ⊤ := by
    refine top_unique fun y _ a ha => ?_
    rw [Ideal.mem_bot.mp ha,map_zero]
  rw [IsSemisimpleAd,he] at h
  exact hn (h (k ∙ z) le_top hz)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

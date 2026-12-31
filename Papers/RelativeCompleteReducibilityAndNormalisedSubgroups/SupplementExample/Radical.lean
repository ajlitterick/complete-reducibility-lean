import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Components

/-! # The unipotent radical of the centraliser in Remark 3.2 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (a : k)
local notation:max "A" => Coords a
local notation:max "N" => WithConv (Coords a →ₐ[k] k)
local notation:max "I" S:max => vanishingIdeal k (Coords a) S
local notation:max "V" J:max => killSubgroup (k := k) J

private theorem square_unipotent {B : Type u} [CommRing B] [HopfAlgebra k B]
    (x : WithConv (B →ₐ[k] k)) (hx : x * x = 1) : IsUnipotentPoint x := by
  apply (isUnipotentPoint_iff_forall_nilpotent x).mpr
  intro b
  refine ⟨2,?_⟩
  simp only [sq,mul_apply_eq_comp,LinearMap.sub_apply,AlgHom.toLinearMap_apply,
    one_apply_eq_self,map_sub]
  have he : rightTransAlgHom x (rightTransAlgHom x b) = b := by
    rw [← AlgHom.comp_apply,← rightTransAlgHom_mul,hx,rightTransAlgHom_one,AlgHom.id_apply]
  have hd (w : B) : w + w = 0 := by rw [← two_smul k w,CharTwo.two_eq_zero,zero_smul]
  rw [he,sub_eq_zero,sub_eq_add_neg,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (hd _),
    neg_eq_of_add_eq_zero_left (hd _),add_comm]

theorem U_unipotent : IsUnipotent k (Spec[k] (A ⧸ I (U a))) := by
  apply isUnipotent_iff_forall_isUnipotentPoint.mpr
  intro y
  apply square_unipotent
  let J := I (U a)
  let f := kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)
  apply kPointsPullHom_mk_injective J
  change f (y*y) = f 1
  rw [map_mul,map_one]
  obtain ⟨z,hz⟩ := show f y ∈ U a from U_closed a (f y) (killsIdeal_kPointsPullHom_mk J y)
  rw [← hz,← map_mul,show z * z = 1 from CharTwo.add_self_eq_zero z.toAdd,map_one]

omit [CharP k 2] in
private theorem U_normal (h x : N) (hx : KillsIdeal k A (I (U a)) x) :
    KillsIdeal k A (I (U a)) (h * x * h⁻¹) := by
  rw [mem_center_iff.mp (U_central a (U_closed a x hx)) h,mul_inv_cancel_right]
  exact hx

theorem C_radical : unipotentRadicalIdealOf (k := k) (I (C a)) = I (U a) := by
  have : (I (U a)).IsPrime := (U_connected a).2
  have : IsDomain (A ⧸ I (U a)) := Ideal.Quotient.isDomain _
  apply le_antisymm
  · refine unipotentRadicalIdealOf_le ?_ (U_unipotent a) (fun h x _ => U_normal a h x)
    intro b hb
    exact (mem_vanishingIdeal_iff _ _ _ _).mpr fun x hx =>
      (mem_vanishingIdeal_iff _ _ _ _).mp hb x (U_le_C a hx)
  · let J := unipotentRadicalIdealOf (k := k) (I (C a))
    have : J.IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_quotient_unipotentRadicalIdealOf _)
    rw [← C_identity]
    exact closureIdentityIdeal_le _ J (le_unipotentRadicalIdealOf _) (killsIdeal_one _)

theorem N_not_reductive : ¬ IsReductive k (Spec[k] A) := by
  intro hr
  have : (I (U a)).IsPrime := (U_connected a).2
  have hd : IsDomain (A ⧸ I (U a)) := Ideal.Quotient.isDomain _
  have hn := isNormal_ofHopfIdeal_of_conj (I (U a)) (U_normal a)
  have hle := (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp
    ((unipotentRadical_spec (k := k) («A» := A)).2.2.2 _ hd hn (U_unipotent a))
  rw [isReductive_iff_unipotentRadical_trivial,← unipotentRadicalPoints_eq_bot_iff] at hr
  have hm : g a (false,1,1) ∈ unipotentRadicalPoints k A := by
    apply (killsIdeal_unipotentRadicalIdeal_iff _).mp
    exact fun b hb => (mem_vanishingIdeal_iff _ _ _ _).mp (hle hb) _
      ((g_U a false 1 1).mpr ⟨rfl,rfl⟩)
  rw [hr,mem_bot,← g_one a,(g_inj a).eq_iff] at hm
  exact one_ne_zero (congrArg (fun p : Data k => p.2.2) hm : (1 : k) = 0)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

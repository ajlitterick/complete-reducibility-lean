import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviImageInterval

/-! # Comparing retractions attached to commuting cocharacters -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open CommutingCocharacters

section Ring

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

theorem limitMap_coeff (c : Cocharacter R (Spec[R] A)) (x : dynamicParabolic R A c) (a : A) :
    ((Spec.mapMulEquiv (R := R) (S := A) (T := R)).symm (limitMap R A c x)).ofConv a =
      ((Spec.mapMulEquiv (R := R) (S := A) (T := R)).symm x.val).ofConv (dynCoeff R c 0 a) := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := R)).surjective y
  obtain ⟨l, hl, he⟩ := limitMap_mapMulEquiv R A c g
    ((mem_dynamicParabolic_mapMulEquiv_iff R A c g).mp hy)
  rw [he, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hl]

/-- Whenever both iterated limits exist, they agree. -/
theorem limitMap_commute (hcd : CocharsCommute c d)
    {x : Points (Spec[R] A) (baseSpec R)}
    (hc : x ∈ dynamicParabolic R A c) (hd : x ∈ dynamicParabolic R A d)
    (hl : limitMap R A c ⟨x, hc⟩ ∈ dynamicParabolic R A d)
    (hm : limitMap R A d ⟨x, hd⟩ ∈ dynamicParabolic R A c) :
    limitMap R A d ⟨_, hl⟩ = limitMap R A c ⟨_, hm⟩ := by
  apply (Spec.mapMulEquiv (R := R) (S := A) (T := R)).symm.injective
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  simp only [limitMap_coeff, dynCoeff_comm c d hcd]

theorem limitMap_eq_of_common_levi (hcd : CocharsCommute c d)
    (he : dynamicLevi R A c = dynamicLevi R A d)
    {x : Points (Spec[R] A) (baseSpec R)}
    (hc : x ∈ dynamicParabolic R A c) (hd : x ∈ dynamicParabolic R A d) :
    limitMap R A c ⟨x, hc⟩ = limitMap R A d ⟨x, hd⟩ := by
  have hl : limitMap R A c ⟨x, hc⟩ ∈ dynamicLevi R A d :=
    he.le (limitMap_mem_dynamicLevi R A c ⟨x, hc⟩)
  have hm : limitMap R A d ⟨x, hd⟩ ∈ dynamicLevi R A c :=
    he.ge (limitMap_mem_dynamicLevi R A d ⟨x, hd⟩)
  have hp := dynamicLevi_le_dynamicParabolic R A d hl
  have hq := dynamicLevi_le_dynamicParabolic R A c hm
  exact (limitMap_eq_self_of_mem_dynamicLevi d ⟨_, hp⟩ hl).symm.trans
    ((limitMap_commute hcd hc hd hp hq).trans (limitMap_eq_self_of_mem_dynamicLevi c ⟨_, hq⟩ hm))

/-- Retraction along c does not change on first retracting along d
if the latter kernel is contained in the former. -/
theorem limitMap_limitMap_of_unipotent_le
    (hu : dynamicUnipotent R A d ≤ dynamicUnipotent R A c)
    {x : Points (Spec[R] A) (baseSpec R)} (hc : x ∈ dynamicParabolic R A c)
    (hd : x ∈ dynamicParabolic R A d)
    (hl : limitMap R A d ⟨x, hd⟩ ∈ dynamicParabolic R A c) :
    limitMap R A c ⟨_, hl⟩ = limitMap R A c ⟨x, hc⟩ := by
  have hm := hu (inv_limitMap_mul_mem_dynamicUnipotent d ⟨x, hd⟩)
  have he := ((mem_dynamicUnipotent_iff R A c _).mp hm).2
  change limitMap R A c ((⟨_, hl⟩ : dynamicParabolic R A c)⁻¹ * ⟨x, hc⟩) = 1 at he
  rw [map_mul, map_inv, inv_mul_eq_one] at he
  exact he

end Ring

section Field

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  {c d : Cocharacter k (Spec[k] A)}

theorem CocharFactorsThrough.cocharsCommute (h : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    CocharsCommute c d := by
  have he (s t : kˣ) : cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s :=
    (mem_leviSubgroup_iff_commute c _).mp ((killsIdeal_levi_iff k _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ d).mp h t)) s
  obtain ⟨T, hT, a, b, rfl, rfl⟩ := BMR.exists_commutative_subgroup_of_cocharEval_commute c d he
  exact cocharsCommute_cocharacter T a b

theorem dynamicLevi_le_of_le_parabolic_of_commute (hG : IsReductive k (Spec[k] A))
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (hl : dynamicLevi k A c ≤ dynamicParabolic k A d) :
    dynamicLevi k A c ≤ dynamicLevi k A d := by
  have he := inf_eq_right.mpr hl
  have hm (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ dynamicLevi k A c :=
    (killsIdeal_levi_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hcd t)
  exact he.ge.trans (dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG d hm ⟨c, he⟩)

end Field

end AlgebraicGeometry.GroupScheme

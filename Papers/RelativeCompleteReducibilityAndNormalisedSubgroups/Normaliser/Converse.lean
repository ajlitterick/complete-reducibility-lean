import AlgGroups.Structure.Subgroups.NormaliserComponent
import CompleteReducibility.NormalSubgroupRelative
import CompleteReducibility.Relative.Actors

/-! # Normalisation in the reverse implication in Remark 3.4

The normalisation hypothesis in the reverse direction.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
local notation "K₀" K:max => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))

/-- GLR Remark 3.4. If K° normalises a reductive H then H lies in the Levi
for the original cocharacter of K. -/
theorem remark_3_4 (hG : IsReductive k (Spec[k] A)) (K H : Ideal A) [K.IsHopfIdeal k]
    [H.IsHopfIdeal k] (hH : IsReductive k (Spec[k] (A ⧸ H)))
    (hn : (V (identityComponentIdeal k (A ⧸ K))).map (inc K) ≤ Subgroup.normalizer (SetLike.coe (V H))) :
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K)
      ((V H).map (ev A).toMonoidHom) := by
  have := isReduced_of_isReductive hG
  have := isReduced_of_isReductive hH
  have := (comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))).1
  refine (component_actor K _).mpr ((actor_test hG _ _).mpr ?_)
  rw [comap_points]
  intro c hc hp
  refine ⟨1,one_mem _,one_mem _,?_⟩
  obtain ⟨n,e,z,d,hn',he,hz,hd,hed⟩ := exists_centralising_mul_cochar_of_normalises H hH c
    fun t x hx => (Subgroup.mem_normalizer_iff.mp (hn (hc t)) x).mp hx
  have horb (x) (hx : x ∈ V H) : orbitHom k k e x = orbitHom k k d x :=
    orbitHom_eq_of_commute hed (hz x hx) fun t => (hz _ (hd t) t).symm
  have hp' : V H ≤ parSubgroup k k d := by
    intro x hx
    have hx' := hp hx
    rw [← he.mem_parSubgroup_iff hn',mem_parSubgroup_iff] at hx'
    rw [mem_parSubgroup_iff]
    simpa only [← orbitHom_coeff,horb x hx] using hx'
  have hr : IsGCompletelyReducible k (A ⧸ H)
      ((⊤ : Subgroup (Pt (A ⧸ H))).map (ev (A ⧸ H)).toMonoidHom) := by
    rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr (ev (A ⧸ H)).surjective]
    exact isGCompletelyReducible_top k _
  obtain ⟨u,hu,_,hl⟩ := exists_conj_le_leviSubgroup_of_quotient H hH ⊤ hr d
    ((cocharFactorsThrough_iff_forall_cocharEval H d).mpr fun t => (mem_killSubgroup_iff _ _).mp (hd t))
    (by rw [map_top_pull_mk_eq_killSubgroup]; exact hp')
  rw [map_top_pull_mk_eq_killSubgroup] at hl
  have hu' := (mem_killSubgroup_iff H _).mpr hu
  intro x hx
  have h := hl (u * x * u⁻¹) (mul_mem (mul_mem hu' hx) (inv_mem hu'))
  rw [show u⁻¹ * (u * x * u⁻¹) * u = x by group,mem_leviSubgroup_iff] at h
  rw [inv_one,one_mul,mul_one,← he.leviSubgroup_eq hn',mem_leviSubgroup_iff]
  simpa only [← orbitHom_coeff,horb x hx] using h

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups

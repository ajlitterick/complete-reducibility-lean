import Mathlib.Algebra.CharP.Two
import AlgGroups.Structure.GIT.Luna
import AlgGroups.Structure.Lie.Separability.InnerAction

/-! # The centraliser of a torus normaliser containing inversion in characteristic two -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CharP k 2] [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "inc" J:max => kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)
local notation:max "V" J:max => killSubgroup (k := k) J

omit [IsAlgClosed k] in
theorem char_two_one {a : k} (h : a * a = 1) : a = 1 := by
  rwa [← sq,sq_eq_one_iff,CharTwo.neg_one_eq_one,or_self] at h

theorem torus_two_torsion (hT : IsTorus k (Spec[k] B))
    {x : Pt B} (hx : x * x = 1) : x = 1 := by
  obtain ⟨_,⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  apply WithConv.ofConv_injective
  apply algHom_ext_groupLike e
  intro a
  have ha : (1 : Pt B).ofConv a.val = 1 := by
    rw [AlgHom.convOne_apply,a.isGroupLikeElem_val.counit_eq_one,map_one]
  rw [ha]
  apply char_two_one
  have h : (x * x).ofConv a.val = 1 := hx.symm ▸ ha
  rwa [AlgHom.convMul_apply,a.isGroupLikeElem_val.comul_eq_tmul_self,
    Algebra.TensorProduct.lift_tmul] at h

variable [Algebra.FiniteType k B] [IsDomain B]
variable (hred : IsReductive k (Spec[k] B))
  (I : Ideal B) [I.IsHopfIdeal k] [IsDomain (B ⧸ I)] (hT : IsMaxTorusIdeal k B I)

include hred hT in
theorem centralizer_normaliser_eq_bot {s : Pt B} (hs : s ∈ normaliserPoints k I)
    (hi : ∀ x ∈ V I, s * x * s⁻¹ = x⁻¹) : centralizer (normaliserPoints k I : Set (Pt B)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hc := mem_centralizer_iff.mp hx
  have ht : x ∈ V I := by
    rw [mem_killSubgroup_iff,← centraliserIdeal_maximalTorus_eq_self hred I hT,
      killsIdeal_centraliserIdeal_kPoints_iff]
    intro y hy
    refine mul_inv_eq_iff_eq_mul.mpr (hc y ?_).symm
    have hle : V I ≤ normaliserPoints k I := by rw [normaliser_points_eq]; exact le_normalizer
    exact hle ((mem_killSubgroup_iff _ _).mpr hy)
  have h := hi x ht
  rw [hc s hs,mul_inv_cancel_right] at h
  have hxx : x * x = 1 := mul_eq_one_iff_eq_inv.mpr h
  obtain ⟨y,rfl⟩ := exists_kPointsPullHom_mk_eq I ((mem_killSubgroup_iff _ _).mp ht)
  have hy : y * y = 1 := (kPointsPullHom_mk_injective I)
    (by rw [map_mul,hxx,map_one])
  rw [mem_bot,torus_two_torsion hT.isTorus hy,map_one]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

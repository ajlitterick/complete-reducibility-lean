import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Weyl.NormaliserParabolic
import AlgGroups.Structure.Weyl.WeylLength

/-! # The normaliser and parabolics defined in a maximal torus

A cocharacter centralising the whole normaliser is fixed by every
reflection. Hence it vanishes on all roots and is central.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
include hr hT

theorem central_of_normaliser_le_parabolic (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough I c) (hn : normaliserPoints k I ≤ parSubgroup k k c) :
    ∀ t, cocharEval c t ∈ center (WithConv (A →ₐ[k] k)) := by
  have hα (α : CharLattice k I) (h : α ∈ rootSet I hT.isTorus) :
      cocharLatticeOf I c hc α = 0 := by
    obtain ⟨g,_,_,_,hg⟩ := exists_weyl_rootLevi I hr hT h
    obtain ⟨hd,he⟩ := exists_cocharConj_cocharLatticeOf I hT g c hc
    have hl := mem_leviSubgroup_of_mem_normaliserPoints_of_mem_parSubgroup hr hT hc
      g.property (hn g.property)
    have hd' : cocharConj g.val c = c := by
      apply cochar_ext_eval
      intro s
      rw [cocharEval_cocharConj,← (mem_leviSubgroup_iff_commute c _).mp hl s,mul_inv_cancel_right]
    have hfix : cocharLatticeOf I c hc =
        (QuotientGroup.mk g : WeylGroup k I) • cocharLatticeOf I c hc := by
      rw [← he]
      congr
      exact hd'.symm
    have hx := DFunLike.congr_fun hfix ((QuotientGroup.mk g : WeylGroup k I) • α)
    rw [weylGroup_smul_cocharLattice_apply,inv_smul_smul,hg,map_neg] at hx
    omega
  have hl : dynamicLeviIdeal k A c = ⊥ := by
    rw [← dynamicLeviIdeal_trivial k A]
    apply (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I hT.isTorus _ _ hc
      (cocharFactorsThrough_trivialCocharacter I)).mpr
    intro α h
    rw [hα α h,cocharLatticeOf_trivialCocharacter]
    simp
  intro t
  rw [mem_center_iff]
  intro x
  have hx : x ∈ leviSubgroup k k c := by
    rw [← killsIdeal_levi_iff,hl]
    intro a ha
    rw [Ideal.mem_bot.mp ha,map_zero]
  exact ((mem_leviSubgroup_iff_commute c x).mp hx t).symm

end AlgebraicGeometry.GroupScheme

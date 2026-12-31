/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.UnipotentRadicalRelative
import AlgGroups.Structure.Tori.TorusCent

/-!
# Fitting a reductive intersection into a Levi

Over an algebraically closed field, a reductive subgroup inside P(c) through
which c factors lies in L(c). This gives the Levi containment needed for
relative complete reducibility once a representative of P can be chosen
with image in Q. No connectedness is required.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- In a reductive group a cocharacter whose parabolic is the whole group
has the whole group as Levi. Compare with the trivial cocharacter. -/
theorem dynamicLevi_eq_top_of_dynamicParabolic_eq_top
    (hred : IsReductive k (Spec[k] A)) (c : Cocharacter k (Spec[k] A))
    (hP : dynamicParabolic k A c = ⊤) : dynamicLevi k A c = ⊤ := by
  obtain ⟨u, -, hu⟩ := exists_dynamicUnipotent_dynamicLevi_conj_eq hred
    (trivialCocharacter k _) c ((dynamicParabolic_trivial k A).trans hP.symm)
  rw [← conjSubgroup_dynamicLevi, dynamicLevi_trivial] at hu
  rw [← hu]
  ext x
  simp [mem_conjSubgroup_iff]

/-- A Levi of P(c) contained in L(c) equals L(c). Use the common
unipotent radical and the Levi decompositions, with no dimension argument. -/
theorem IsRLeviOf.eq_dynamicLevi_of_le
    (hred : IsReductive k (Spec[k] A)) {c : Cocharacter k (Spec[k] A)}
    {L : Subgroup (Points (Spec[k] A) (baseSpec k))}
    (hL : IsRLeviOf k A L (dynamicParabolic k A c)) (hle : L ≤ dynamicLevi k A c) :
    L = dynamicLevi k A c := by
  obtain ⟨d, hp, rfl⟩ := hL
  have hu : dynamicUnipotent k A d = dynamicUnipotent k A c := by
    rw [← unipotentRadicalOfPoints_dynamicParabolic hred d, ← hp,
      unipotentRadicalOfPoints_dynamicParabolic hred c]
  refine le_antisymm hle ?_
  intro x hx
  obtain ⟨⟨l, u⟩, he, -⟩ :=
    dynamicParabolic_decomp k A d (hp.le (dynamicLevi_le_dynamicParabolic k A c hx))
  change x = l.val * u.val at he
  have h1 : u.val ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A c := by
    refine ⟨?_, hu.le u.property⟩
    rw [← inv_mul_eq_iff_eq_mul.mpr he]
    exact (dynamicLevi k A c).mul_mem ((dynamicLevi k A c).inv_mem (hle l.property)) hx
  rw [dynamicLevi_inf_dynamicUnipotent, Subgroup.mem_bot] at h1
  rw [he, h1, mul_one]
  exact l.property

/-- Suppose M is reductive, c factors through M and M(k) ≤ P(c).
Restrict c to M and compare with the trivial cocharacter there.
The ambient group need not be reductive. -/
theorem le_dynamicLevi_of_reductive_of_cocharFactorsThrough
    (I : Ideal A) [I.IsHopfIdeal k]
    (hred : IsReductive k (Spec[k] (A ⧸ I)))
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (hP : (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
      dynamicParabolic k A c) :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
      dynamicLevi k A c := by
  have ht : dynamicParabolic k (A ⧸ I) (cocharRestrict I c hc) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).surjective x
    rw [← killsIdeal_parabolic_iff_mem, ← map_mk_dynamicParabolicIdeal,
      killsIdeal_map_mk_iff, killsIdeal_parabolic_iff_mem]
    exact hP ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr
      (killsIdeal_kPointsPullHom_mk I g))
  have hl := dynamicLevi_eq_top_of_dynamicParabolic_eq_top hred _ ht
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq I
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mp hx)
  rw [← killsIdeal_levi_iff_mem, ← killsIdeal_map_mk_iff, map_mk_dynamicLeviIdeal I c hc,
    killsIdeal_levi_iff_mem, hl]
  exact Subgroup.mem_top _

/-- Pointwise version for any reductive closed subgroup of an affine
algebraic group. Containing c(kˣ) is enough over the algebraically closed field. -/
theorem le_dynamicLevi_of_reductive_of_cocharEval_mem [Algebra.FiniteType k A]
    {M : ClosedSubgroupScheme (Spec[k] A)} (hM : M.IsReductive k)
    (c : Cocharacter k (Spec[k] A))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ M.pointsSubgroup (baseSpec k))
    (hp : M.pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A c) :
    M.pointsSubgroup (baseSpec k) ≤ dynamicLevi k A c := by
  obtain ⟨I, hI, h₁, h₂⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv M
  have hm : M.pointsSubgroup (baseSpec k) =
      (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) :=
    le_antisymm (ClosedSubgroupScheme.pointsSubgroup_mono h₁ _)
      (ClosedSubgroupScheme.pointsSubgroup_mono h₂ _)
  rw [hm] at hc hp ⊢
  refine le_dynamicLevi_of_reductive_of_cocharFactorsThrough I
    (isReductive_quotient_of_le_of_le M hM I h₁ h₂) c ?_ hp
  exact (cocharFactorsThrough_iff_forall_cocharEval I c).mpr fun t =>
    (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mp (hc t)

/-- The intersection argument needs only reductivity of the intersection
on points and the image condition on c. -/
theorem dynamicParabolic_inf_le_dynamicLevi_of_reductive_inf [Algebra.FiniteType k A]
    (c : Cocharacter k (Spec[k] A)) {Q : Subgroup (Points (Spec[k] A) (baseSpec k))}
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ Q)
    {M : ClosedSubgroupScheme (Spec[k] A)} (hM : M.IsReductive k)
    (he : dynamicParabolic k A c ⊓ Q = M.pointsSubgroup (baseSpec k)) :
    dynamicParabolic k A c ⊓ Q ≤ dynamicLevi k A c := by
  rw [he]
  refine le_dynamicLevi_of_reductive_of_cocharEval_mem hM c ?_ (he.ge.trans inf_le_left)
  intro t
  rw [← he]
  exact ⟨(killsIdeal_parabolic_iff_mem c _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
      (cocharFactorsThrough_dynamicParabolicIdeal c) t), hc t⟩

/-- In a reductive group, any ambient R-Levi is realised by a reductive
closed subgroup. -/
theorem IsRLevi.exists_reductive_points {L : Subgroup (Points (Spec[k] A) (baseSpec k))}
    (hL : IsRLevi k A L) (hG : IsReductive k (Spec[k] A)) :
    ∃ M : ClosedSubgroupScheme (Spec[k] A), M.IsReductive k ∧ L = M.pointsSubgroup (baseSpec k) := by
  obtain ⟨d, hd⟩ := hL
  exact ⟨dynamicLeviScheme k A d, isReductive_dynamicLevi_of_isReductive hG d,
    hd.trans (dynamicLeviScheme_pointsSubgroup k A d).symm⟩

/-- Suppose the intersection of P(c) with Q is an ambient R-Levi and Q
contains the image of c. Then the intersection lies in L(c). Q can be an
arbitrary subgroup and no equality with P(-c) is asserted. -/
theorem dynamicParabolic_inf_le_dynamicLevi_of_isRLevi
    (hred : IsReductive k (Spec[k] A)) (c : Cocharacter k (Spec[k] A))
    {Q : Subgroup (Points (Spec[k] A) (baseSpec k))}
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ Q)
    (hL : IsRLevi k A (dynamicParabolic k A c ⊓ Q)) :
    dynamicParabolic k A c ⊓ Q ≤ dynamicLevi k A c := by
  have := finiteType_of_isReductive hred
  obtain ⟨M, hM, he⟩ := hL.exists_reductive_points hred
  exact dynamicParabolic_inf_le_dynamicLevi_of_reductive_inf c hc hM he

end AlgebraicGeometry.GroupScheme

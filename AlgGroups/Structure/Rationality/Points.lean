/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Cocharacters
import AlgGroups.Structure.Dynamic.CommutingCocharacters

/-! # Ground-field points in a geometric fibre -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable (F k A₀) in
/-- The image of the group of ground-field points in the geometric fibre. -/
noncomputable def rationalPoints : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) :=
  ((Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).toMonoidHom.comp (pointExt k)).range

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))} {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem mem_rationalPoints_iff :
    g ∈ rationalPoints F k A₀ ↔
      ∃ u : WithConv (A₀ →ₐ[F] F), Spec.mapMulEquiv (pointExt k u) = g := Iff.rfl

/-- Rational cocharacters in a closed subgroup are stable under conjugation by its ground points. -/
theorem RationalIn.conj (hc : RationalIn F K c)
    (hg : g ∈ rationalPoints F k A₀) (hgK : g ∈ K.pointsSubgroup (baseSpec k)) :
    RationalIn F K (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) := by
  constructor
  · obtain ⟨d₀, rfl⟩ := hc.1
    obtain ⟨u, rfl⟩ := mem_rationalPoints_iff.mp hg
    exact ⟨_, cocharExt_conj k d₀ u⟩
  · obtain ⟨d, rfl⟩ := hc.lift
    obtain ⟨x, rfl⟩ := hgK
    exact (K.exists_cocharacter_iff_hom_mem _).mp
      ⟨Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ x) d, by
        rw [K.cocharacter_conj, Category.assoc]
        rfl⟩

theorem mapMulEquiv_mem_rationalPoints_iff (x : WithConv ((k ⊗[F] A₀) →ₐ[k] k)) :
    Spec.mapMulEquiv x ∈ rationalPoints F k A₀ ↔
      ∀ a : A₀, ∃ r : F, x.ofConv (1 ⊗ₜ[F] a) = algebraMap F k r := by
  rw [mem_rationalPoints_iff]
  constructor
  · rintro ⟨u, hu⟩
    obtain rfl := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).injective hu
    exact fun a => ⟨u.ofConv a, by rw [pointExt_apply_tmul, one_mul]⟩
  · intro h
    let y := extPts F k A₀ k x
    have hy (a : A₀) : y.ofConv a ∈ (⊥ : Subalgebra F k) := by
      obtain ⟨r, hr⟩ := h a
      exact ⟨r, hr.symm⟩
    let u := (Algebra.botEquiv F k).toAlgHom.comp (y.ofConv.codRestrict ⊥ hy)
    refine ⟨toConv u, congrArg Spec.mapMulEquiv ?_⟩
    apply (extPts F k A₀ k).injective
    rw [extPts_pointExt]
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    rw [convPost_ofConv_apply]
    have he := (Algebra.botEquiv F k).symm_apply_apply (y.ofConv.codRestrict ⊥ hy a)
    rw [Algebra.botEquiv_symm_apply] at he
    exact congrArg Subtype.val he

theorem mem_rationalPoints_of_tensor (x : WithConv ((k ⊗[F] A₀) →ₐ[k] k))
    (h : convPost F A₀ (Algebra.TensorProduct.includeLeft : k →ₐ[F] k ⊗[F] k)
          (extPts F k A₀ k x) =
        convPost F A₀ (Algebra.TensorProduct.includeRight : k →ₐ[F] k ⊗[F] k)
          (extPts F k A₀ k x)) :
    Spec.mapMulEquiv x ∈ rationalPoints F k A₀ := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap F k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F k).injective)
  have h1 : ρ 1 = 1 := by
    have he := LinearMap.congr_fun hρ 1
    rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at he
  apply (mapMulEquiv_mem_rationalPoints_iff _).mpr
  intro a
  have he := congrArg (fun z : WithConv (A₀ →ₐ[F] k ⊗[F] k) => z.ofConv a) h
  simp only [convPost_ofConv_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.includeLeft_apply, extPts_apply] at he
  refine ⟨ρ (x.ofConv (1 ⊗ₜ[F] a)), ?_⟩
  have hh := congrArg (fun z => TensorProduct.lid F k
    (TensorProduct.map ρ (LinearMap.id (R := F) (M := k)) z)) he
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    h1, Algebra.smul_def, map_one, one_mul, mul_one] using hh.symm

theorem RationalCochar.limit (hc : RationalCochar F c) (x : dynamicParabolic k (k ⊗[F] A₀) c)
    (hx : x.val ∈ rationalPoints F k A₀) :
    limitMap k (k ⊗[F] A₀) c x ∈ rationalPoints F k A₀ := by
  obtain ⟨d₀, rfl⟩ := hc
  obtain ⟨g, hg⟩ := x
  obtain ⟨u, rfl⟩ := mem_rationalPoints_iff.mp hx
  obtain ⟨z, hz, he⟩ := CommutingCocharacters.limitMap_mapMulEquiv k (k ⊗[F] A₀) (cocharExt k d₀)
    (pointExt k u) ((mem_dynamicParabolic_mapMulEquiv_iff k (k ⊗[F] A₀) _ _).mp hg)
  rw [he, mapMulEquiv_mem_rationalPoints_iff]
  intro a
  exact ⟨u.ofConv (dynCoeff F d₀ 0 a), by
    rw [hz, dynCoeff_cocharExt_one_tmul, pointExt_apply_tmul, one_mul]⟩

end AlgebraicGeometry.GroupScheme

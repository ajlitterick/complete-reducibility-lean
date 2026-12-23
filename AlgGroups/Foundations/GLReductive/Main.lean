/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.ReductiveGroup
import AlgGroups.Foundations.GLReductive.Points
import AlgGroups.Foundations.GLReductive.Smooth
import AlgGroups.Foundations.GLReductive.NormalUnipotent
import AlgGroups.Foundations.GLReductive.UnipotentPowers

/-!
# `GL_n` is reductive

`isReductive_GLScheme`: for every field `K` and finite type `n`, the group scheme `GL_n` over
`K` is reductive in the sense of `AlgGroups.Foundations.ReductiveGroup`: it is affine and smooth, and
every smooth normal unipotent closed subgroup scheme `U` of its geometric fibre is trivial.
(Connectedness of `U` is not needed.)

## Proof

Let `k = K̄` and let `U ≤ (GL_n)_k` be normal, smooth and unipotent, with a closed embedding
`φ : U ⟶ U_m`.

1. `U(k)` embeds in `GL_n(k)` with normal image (`geomMatrixHom`) and in the unitriangular group
   of `GL_m(k)` (`unipotentMatrixHom`).
2. Every element of the image of `U(k)` in `GL_n(k)` is a unipotent matrix
   (`isNilpotent_geomMatrixHom_sub_one`).
   * In characteristic `p`, unitriangular matrices have `p`-power order, so the same holds in
     `U(k)` and in its image.
   * In characteristic `0`, the entries of `ρ(x)` are polynomial functions of the entries of
     the unitriangular matrix of `x` (because `φ` is a closed immersion), so the entries of
     `ρ(x)^j = ρ(x^j)` are polynomial functions of `j`, which forces `ρ(x)` to be unipotent.
3. A normal subgroup of `GL_n(k)` consisting of unipotent matrices is trivial
   (`Matrix.GeneralLinearGroup.eq_bot_of_normal_of_forall_isNilpotent_sub_one`), so `U(k) = 1`.
4. `U` is smooth over a field, hence reduced; a reduced group scheme locally of finite type over
   an algebraically closed field with only the trivial rational point is trivial.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-- Pulling back points along an isomorphism of test objects is a group isomorphism. -/
noncomputable def mapPointsIso {S : Scheme.{u}} (G : Over S) [GrpObj G] {T T' : Over S}
    (e : T' ≅ T) : Points G T ≃* Points G T' where
  toFun g := e.hom ≫ g
  invFun g := e.inv ≫ g
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g₁ g₂ := map_mul (mapPoints G e.hom) g₁ g₂

section Geometric

variable (K : Type u) [Field K] (n : Type) [Fintype n] [DecidableEq n]

/-- `Spec K̄` over `Spec K`, in the two forms that occur. -/
noncomputable def geomTestIso :
    Spec[K] (AlgebraicClosure K) ≅
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).obj
        (baseSpec (AlgebraicClosure K)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure K)
        (AlgebraicClosure K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    rw [Category.id_comp]
    have : CommRingCat.ofHom (algebraMap (AlgebraicClosure K) (AlgebraicClosure K)) = 𝟙 _ := rfl
    rw [this, Spec.map_id, Category.id_comp])

/-- The `K̄`-points of the geometric fibre of `GL_n` over `K` are `GL_n(K̄)`. -/
noncomputable def geomPointsEquiv :
    Points (geom K (GLScheme K n)) (baseSpec (AlgebraicClosure K)) ≃*
      Matrix.GeneralLinearGroup n (AlgebraicClosure K) :=
  (baseChangePointsEquiv _ (GLScheme K n) (baseSpec (AlgebraicClosure K))).trans
    ((mapPointsIso (GLScheme K n) (geomTestIso K)).trans
      ((affinePointsEquiv (R := K) (A := GLHopf K n) (T := AlgebraicClosure K)).symm.trans
        (GLHopf.pointsEquiv K (AlgebraicClosure K) n)))

lemma geomPointsEquiv_apply (p : Points (geom K (GLScheme K n)) (baseSpec (AlgebraicClosure K)))
    (a b : n) :
    (geomPointsEquiv K n p : Matrix n n (AlgebraicClosure K)) a b =
      (Spec.preimage (p.left ≫ pullback.fst (GLScheme K n).hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))).hom
        (glX K n a b) := by
  change (Spec.preimage (𝟙 _ ≫ p.left ≫ pullback.fst (GLScheme K n).hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))).hom
        (glX K n a b) = _
  rw [Category.id_comp]

variable {K n}

/-- For a closed subgroup scheme `U` of the geometric fibre of `GL_n`, the homomorphism
`U(K̄) →* GL_n(K̄)`. -/
noncomputable def geomMatrixHom (U : ClosedSubgroupScheme (geom K (GLScheme K n))) :
    Points U.carrier (baseSpec (AlgebraicClosure K)) →*
      Matrix.GeneralLinearGroup n (AlgebraicClosure K) :=
  (geomPointsEquiv K n).toMonoidHom.comp (U.pointsHom (baseSpec (AlgebraicClosure K)))

lemma geomMatrixHom_injective (U : ClosedSubgroupScheme (geom K (GLScheme K n))) :
    Function.Injective (geomMatrixHom U) :=
  (geomPointsEquiv K n).injective.comp (U.pointsHom_injective _)

lemma geomMatrixHom_apply (U : ClosedSubgroupScheme (geom K (GLScheme K n)))
    (x : Points U.carrier (baseSpec (AlgebraicClosure K))) (a b : n) :
    (geomMatrixHom U x : Matrix n n (AlgebraicClosure K)) a b =
      (Spec.preimage (x.left ≫ U.incl.left ≫ pullback.fst (GLScheme K n).hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))).hom
        (glX K n a b) := by
  change (geomPointsEquiv K n (x ≫ U.incl) : Matrix n n (AlgebraicClosure K)) a b = _
  rw [geomPointsEquiv_apply]
  rfl

instance geomMatrixHom_range_normal (U : ClosedSubgroupScheme (geom K (GLScheme K n)))
    [U.IsNormal] : (geomMatrixHom U).range.Normal := by
  have h : (geomMatrixHom U).range =
      (U.pointsSubgroup (baseSpec (AlgebraicClosure K))).map (geomPointsEquiv K n).toMonoidHom :=
    MonoidHom.range_comp _ _
  rw [h]
  exact Subgroup.Normal.map inferInstance _ (geomPointsEquiv K n).surjective

/-- **Points of a unipotent subgroup of `GL_n` are unipotent matrices.** -/
theorem isNilpotent_geomMatrixHom_sub_one (U : ClosedSubgroupScheme (geom K (GLScheme K n)))
    (hU : IsUnipotent (AlgebraicClosure K) U.carrier)
    (x : Points U.carrier (baseSpec (AlgebraicClosure K))) :
    IsNilpotent ((geomMatrixHom U x : Matrix n n (AlgebraicClosure K)) - 1) := by
  obtain ⟨m, φ, hφ, hφcl⟩ := hU
  have := hφ
  have := hφcl
  -- the unitriangular matrix of every point is unipotent
  have hψ : ∀ z : Points U.carrier (baseSpec (AlgebraicClosure K)),
      IsNilpotent ((unipotentMatrixHom (AlgebraicClosure K) m φ z :
        Matrix (Fin m) (Fin m) (AlgebraicClosure K)) - 1) := fun z =>
    isNilpotent_sub_one_of_unitriangular _
      (fun i j hij => unipotentMatrixHom_lower _ m φ z i j hij)
      (fun i => unipotentMatrixHom_diag _ m φ z i)
  have hψinj := unipotentMatrixHom_injective (AlgebraicClosure K) m φ
  obtain ⟨p, hp⟩ := CharP.exists (AlgebraicClosure K)
  rcases CharP.char_is_prime_or_zero (AlgebraicClosure K) p with hprime | rfl
  · -- characteristic `p`
    have := Fact.mk hprime
    obtain ⟨r, hr⟩ := exists_pow_char_pow_eq_one_of_isNilpotent_sub_one p _ (hψ x)
    have hx : x ^ (p ^ r) = 1 := by
      apply hψinj
      rw [map_pow, map_one, hr]
    apply isNilpotent_sub_one_of_pow_char_pow_eq_one p _ r
    rw [← map_pow, hx, map_one]
  · -- characteristic `0`
    have : CharZero (AlgebraicClosure K) := CharP.charP_to_charZero _
    apply isNilpotent_sub_one_of_pow_apply_eq_eval
    intro a b
    have hcl₁ : IsClosedImmersion (upperUnipotentSubgroup (AlgebraicClosure K) m).incl.left :=
      (upperUnipotentSubgroup (AlgebraicClosure K) m).isClosedImmersion
    have hcl : IsClosedImmersion
        (φ.left ≫ (upperUnipotentSubgroup (AlgebraicClosure K) m).incl.left) :=
      IsClosedImmersion.comp _ _
    obtain ⟨c, hc⟩ := @exists_preimage_eq_of_isClosedImmersion _
      (.of (GLHopf K n)) (.of (GLHopf (AlgebraicClosure K) (Fin m)))
      (U.incl.left ≫ pullback.fst (GLScheme K n).hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
      (φ.left ≫ (upperUnipotentSubgroup (AlgebraicClosure K) m).incl.left) hcl (glX K n a b)
    obtain ⟨q, hq⟩ := GLHopf.exists_polynomial_eval_pow (AlgebraicClosure K) (Fin m)
      (unipotentMatrixHom (AlgebraicClosure K) m φ x) (hψ x) c
    refine ⟨q, fun j => ?_⟩
    rw [← hq j, ← map_pow, pointsEquiv_symm_unipotentMatrixHom,
      ← hc (.of (AlgebraicClosure K)) (x ^ j).left, ← geomMatrixHom_apply, map_pow]
    rfl

/-- A normal unipotent closed subgroup scheme of the geometric fibre of `GL_n` has only the
trivial `K̄`-point. -/
theorem eq_one_of_isNormal_of_isUnipotent (U : ClosedSubgroupScheme (geom K (GLScheme K n)))
    [U.IsNormal] (hU : IsUnipotent (AlgebraicClosure K) U.carrier)
    (x : Points U.carrier (baseSpec (AlgebraicClosure K))) : x = 1 := by
  have hbot := Matrix.GeneralLinearGroup.eq_bot_of_normal_of_forall_isNilpotent_sub_one
    (geomMatrixHom U).range (by
      rintro _ ⟨z, rfl⟩
      exact isNilpotent_geomMatrixHom_sub_one U hU z)
  apply geomMatrixHom_injective U
  rw [map_one]
  have hx : geomMatrixHom U x ∈ (geomMatrixHom U).range := ⟨x, rfl⟩
  rwa [hbot, Subgroup.mem_bot] at hx

end Geometric

/-- A reduced group scheme, locally of finite type over an algebraically closed field, whose only
rational point is the identity, is trivial. -/
theorem isIso_hom_of_forall_points_eq_one {k : Type u} [Field k] [IsAlgClosed k]
    (V : Over (Spec ↧k)) [GrpObj V] [IsReduced V.left] [LocallyOfFiniteType V.hom]
    (h : ∀ x : Points V (baseSpec k), x = 1) : IsIso V.hom := by
  have key : 𝟙 V = CartesianMonoidalCategory.toUnit V ≫ η[V] := by
    apply GroupScheme.ext_of_kPoints
    intro p
    have hp : p = η[V] := by
      have h1 := h ((baseSpecIsoUnit k).hom ≫ p)
      have h2 : p = mapPoints V (baseSpecIsoUnit k).inv ((baseSpecIsoUnit k).hom ≫ p) := by
        simp
      rw [h2, h1, map_one, kPoints_one]
    rw [Category.comp_id, hp, ← Category.assoc]
    have : η[V] ≫ CartesianMonoidalCategory.toUnit V = 𝟙 _ :=
      CartesianMonoidalCategory.toUnit_unique _ _
    rw [this, Category.id_comp]
  refine ⟨η[V].left, ?_, ?_⟩
  · exact (congrArg CommaMorphism.left key).symm
  · exact Over.w η[V]

/-- **`GL_n` is reductive** over any field. -/
instance isReductive_GLScheme (K : Type u) [Field K] (n : Type) [Fintype n] [DecidableEq n] :
    IsReductive K (GLScheme K n) where
  isAffine := inferInstanceAs (IsAffine (Spec ↧(GLHopf K n)))
  smooth := inferInstance
  unipotentRadical_trivial U hnormal hsmooth _ hunip := by
    have := hnormal
    have := hsmooth
    have : IsReduced U.carrier.left := isReduced_of_smooth_of_field U.carrier.hom
    exact isIso_hom_of_forall_points_eq_one U.carrier
      (eq_one_of_isNormal_of_isUnipotent U hunip)

end GroupScheme

end AlgebraicGeometry

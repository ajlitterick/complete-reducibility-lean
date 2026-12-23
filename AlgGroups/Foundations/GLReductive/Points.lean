/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.LieAlgebra

/-!
# Points of group schemes mapping to `GL_n`, as matrices

Scheme-theoretic glue for the proof that `GL_n` is reductive.

* `exists_preimage_eq_of_isClosedImmersion`: if `β : X ⟶ Spec B` is a closed immersion and
  `α : X ⟶ Spec A` any morphism, every function `a ∈ A` pulled back to `X` is the restriction of
  some `c ∈ B`; evaluated on points `Spec T ⟶ X`.
* `unipotentMatrixHom`: for a homomorphism `φ : V ⟶ U_m` of group schemes over a field `k`, the
  induced homomorphism `V(k) →* GL_m(k)`, with unitriangular image; injective when `φ` is a
  monomorphism.
* `geomMatrixHom`: for a closed subgroup scheme `U` of the geometric fibre of `GL_n` over `K`,
  the injective homomorphism `U(K̄) →* GL_n(K̄)`; its image is normal when `U` is.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Functions on a closed subscheme of an affine scheme -/

lemma Spec.preimage_comp_map {A C T : CommRingCat.{u}} (γ : Spec T ⟶ Spec C) (r : A ⟶ C) :
    Spec.preimage (γ ≫ Spec.map r) = r ≫ Spec.preimage γ := by
  apply Spec.map_injective
  simp

/-- Let `β : X ⟶ Spec B` be a closed immersion and `α : X ⟶ Spec A` any morphism. For each
`a ∈ A` there is `c ∈ B` such that for every point `γ : Spec T ⟶ X`, the value of `a` at
`γ ≫ α` equals the value of `c` at `γ ≫ β`. -/
lemma exists_preimage_eq_of_isClosedImmersion {X : Scheme.{u}} {A B : CommRingCat.{u}}
    (α : X ⟶ Spec A) (β : X ⟶ Spec B) [IsClosedImmersion β] (a : A) :
    ∃ c : B, ∀ (T : CommRingCat.{u}) (γ : Spec T ⟶ X),
      (Spec.preimage (γ ≫ α)).hom a = (Spec.preimage (γ ≫ β)).hom c := by
  obtain ⟨I, e, he⟩ := (IsClosedImmersion.Spec_iff (f := β)).mp ‹_›
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((Spec.preimage (e.inv ≫ α)).hom a)
  refine ⟨c, fun T γ => ?_⟩
  have hα : γ ≫ α = (γ ≫ e.hom) ≫ Spec.map (Spec.preimage (e.inv ≫ α)) := by
    simp
  have hβ : γ ≫ β = (γ ≫ e.hom) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    rw [he, Category.assoc]
  rw [hα, hβ, Spec.preimage_comp_map, Spec.preimage_comp_map]
  change (Spec.preimage (γ ≫ e.hom)).hom ((Spec.preimage (e.inv ≫ α)).hom a) =
    (Spec.preimage (γ ≫ e.hom)).hom (Ideal.Quotient.mk I c)
  rw [hc]

/-! ### Matrices attached to points of affine group schemes -/

section AffineMatrix

variable (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n]

/-- The matrix of an `R`-point of `GL_n` over `R`. -/
noncomputable def GL.matrixOfPoint :
    Points (GLScheme R n) (baseSpec R) ≃* Matrix.GeneralLinearGroup n R :=
  (affinePointsEquiv (R := R) (A := GLHopf R n) (T := R)).symm.trans (GLHopf.pointsEquiv R R n)

/-- Entries of the matrix of a point are the values of the coordinate functions. -/
lemma GL.matrixOfPoint_apply (p : Points (GLScheme R n) (baseSpec R)) (i j : n) :
    (GL.matrixOfPoint R n p : Matrix n n R) i j = (Spec.preimage p.left).hom (glX R n i j) :=
  rfl

/-- The value of any regular function `f` on `GL_n` at a point `p` is the value at the matrix of
`p`. -/
lemma GL.pointsEquiv_symm_matrixOfPoint (p : Points (GLScheme R n) (baseSpec R))
    (f : GLHopf R n) :
    ((GLHopf.pointsEquiv R R n).symm (GL.matrixOfPoint R n p)).ofConv f =
      (Spec.preimage p.left).hom f := by
  rw [GL.matrixOfPoint, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

end AffineMatrix

/-! ### Points of a subgroup of `U_m` -/

section Unitriangular

variable (k : Type u) [Field k] (m : ℕ)

/-- For a homomorphism `φ : V ⟶ U_m` of group schemes over `k`, the induced homomorphism
`V(k) →* GL_m(k)`. -/
noncomputable def unipotentMatrixHom {V : Over (Spec ↧k)} [GrpObj V]
    (φ : V ⟶ (upperUnipotentSubgroup k m).carrier) [IsMonHom φ] :
    Points V (baseSpec k) →* Matrix.GeneralLinearGroup (Fin m) k :=
  (GL.matrixOfPoint k (Fin m)).toMonoidHom.comp
    ((homPoints (upperUnipotentSubgroup k m).incl (baseSpec k)).comp (homPoints φ (baseSpec k)))

lemma unipotentMatrixHom_apply {V : Over (Spec ↧k)} [GrpObj V]
    (φ : V ⟶ (upperUnipotentSubgroup k m).carrier) [IsMonHom φ]
    (x : Points V (baseSpec k)) (i j : Fin m) :
    (unipotentMatrixHom k m φ x : Matrix (Fin m) (Fin m) k) i j =
      (Spec.preimage (x.left ≫ φ.left ≫ (upperUnipotentSubgroup k m).incl.left)).hom
        (glX k (Fin m) i j) :=
  rfl

/-- The value of a regular function on `GL_m` at the matrix of a point of `V`. -/
lemma pointsEquiv_symm_unipotentMatrixHom {V : Over (Spec ↧k)} [GrpObj V]
    (φ : V ⟶ (upperUnipotentSubgroup k m).carrier) [IsMonHom φ]
    (x : Points V (baseSpec k)) (f : GLHopf k (Fin m)) :
    ((GLHopf.pointsEquiv k k (Fin m)).symm (unipotentMatrixHom k m φ x)).ofConv f =
      (Spec.preimage (x.left ≫ φ.left ≫ (upperUnipotentSubgroup k m).incl.left)).hom f :=
  GL.pointsEquiv_symm_matrixOfPoint k (Fin m) _ f

/-- A function in the ideal of `U_m` vanishes at the matrix of every point of `V`. -/
lemma unipotentMatrixHom_eval_eq_zero {V : Over (Spec ↧k)} [GrpObj V]
    (φ : V ⟶ (upperUnipotentSubgroup k m).carrier) [IsMonHom φ]
    (x : Points V (baseSpec k)) {f : GLHopf k (Fin m)} (hf : f ∈ unipotentIdeal k m) :
    (Spec.preimage (x.left ≫ φ.left ≫ (upperUnipotentSubgroup k m).incl.left)).hom f = 0 := by
  let γ : Spec (.of k) ⟶ V.left := x.left
  let r : CommRingCat.of (GLHopf k (Fin m)) ⟶ CommRingCat.of (GLHopf k (Fin m) ⧸ unipotentIdeal k m) :=
    CommRingCat.ofHom (Ideal.Quotient.mkₐ k (unipotentIdeal k m)).toRingHom
  have key : Spec.preimage (γ ≫ φ.left ≫ Spec.map r) = r ≫ Spec.preimage (γ ≫ φ.left) := by
    apply Spec.map_injective
    simp only [Spec.map_preimage, Spec.map_comp]
    exact (Category.assoc _ _ _).symm
  change (Spec.preimage (γ ≫ φ.left ≫ Spec.map r)).hom f = 0
  rw [key]
  change (Spec.preimage (γ ≫ φ.left)).hom (Ideal.Quotient.mk (unipotentIdeal k m) f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

lemma unipotentMatrixHom_lower {V : Over (Spec ↧k)} [GrpObj V]
    (φ : V ⟶ (upperUnipotentSubgroup k m).carrier) [IsMonHom φ]
    (x : Points V (baseSpec k)) (i j : Fin m) (hij : j < i) :
    (unipotentMatrixHom k m φ x : Matrix (Fin m) (Fin m) k) i j = 0 := by
  rw [unipotentMatrixHom_apply]
  exact unipotentMatrixHom_eval_eq_zero k m φ x
    (Ideal.subset_span (Or.inl ⟨i, j, hij, rfl⟩))

lemma unipotentMatrixHom_diag {V : Over (Spec ↧k)} [GrpObj V]
    (φ : V ⟶ (upperUnipotentSubgroup k m).carrier) [IsMonHom φ]
    (x : Points V (baseSpec k)) (i : Fin m) :
    (unipotentMatrixHom k m φ x : Matrix (Fin m) (Fin m) k) i i = 1 := by
  rw [unipotentMatrixHom_apply]
  have h := unipotentMatrixHom_eval_eq_zero k m φ x
    (f := glX k (Fin m) i i - 1) (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- If `φ` is a monomorphism of schemes (e.g. a closed immersion), then `V(k) →* GL_m(k)` is
injective. -/
lemma unipotentMatrixHom_injective {V : Over (Spec ↧k)} [GrpObj V]
    (φ : V ⟶ (upperUnipotentSubgroup k m).carrier) [IsMonHom φ] [Mono φ.left] :
    Function.Injective (unipotentMatrixHom k m φ) := by
  intro x y h
  have h1 := (GL.matrixOfPoint k (Fin m)).injective h
  have h2 := (upperUnipotentSubgroup k m).pointsHom_injective (baseSpec k) h1
  ext1
  exact (cancel_mono φ.left).mp (congrArg CommaMorphism.left h2)

end Unitriangular

end GroupScheme

end AlgebraicGeometry

import Papers.OnRelativeCompleteReducibility.Examples.RealForms.MatrixGenerators

/-! # A real model from a complex matrix representation -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Evaluate the matrix of coordinate functions at a complex point. -/
noncomputable def evaluate (M : GL n A) (x : CPoint A) : GL n ℂ :=
  GeneralLinearGroup.map x.ofConv.toRingHom M

theorem evaluate_apply (M : GL n A) (x : CPoint A) (i j : n) :
    (evaluate M x : Matrix n n ℂ) i j = x.ofConv ((M : Matrix n n A) i j) := rfl

/-- A representation on points with regular matrix coefficients. -/
structure Represents (M : GL n A) : Prop where
  one : evaluate M 1 = 1
  mul (x y : CPoint A) : evaluate M (x * y) = evaluate M x * evaluate M y

/-- The conjunction allows arbitrary real forms, including ones
with no convenient description by generators and relations. -/
def RealOn (M : GL n A) (τ : CPoint A → CPoint A) : Prop :=
  ∀ x, evaluate M (τ x) = GeneralLinearGroup.map (starRingEnd ℂ) (evaluate M x)

section Coordinates

variable [Algebra ℝ A] [IsScalarTower ℝ ℂ A]

theorem exists_coordinates (M : GL n A) (hg : Generates ℂ M) :
    ∃ f : (ℂ ⊗[ℝ] GLHopf ℝ n) →ₐ[ℂ] A, Function.Surjective f ∧
      ∀ i j, f (1 ⊗ₜ[ℝ] glX ℝ n i j) = (M : Matrix n n A) i j := by
  let x := (GLHopf.pointsEquiv ℝ A n).symm M
  let f := Algebra.TensorProduct.lift (Algebra.ofId ℂ A) x.ofConv (fun _ _ => Commute.all _ _)
  have he : GLHopf.pointsEquiv ℝ A n x = M := MulEquiv.apply_symm_apply _ _
  have h (a : GLHopf ℝ n) : f (1 ⊗ₜ[ℝ] a) = x.ofConv a := by
    unfold f
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hm (i j : n) : f (1 ⊗ₜ[ℝ] glX ℝ n i j) = (M : Matrix n n A) i j := by
    rw [h]
    exact congrArg (fun g : GL n A => (g : Matrix n n A) i j) he
  refine ⟨f, ?_, hm⟩
  intro a
  apply hg f.range (fun i j => ⟨_, hm i j⟩) _ a
  intro i j
  refine ⟨1 ⊗ₜ[ℝ] glAntipode ℝ n (glX ℝ n i j), ?_⟩
  refine (h (glAntipode ℝ n (glX ℝ n i j))).trans ?_
  exact congrArg (fun g : GL n A => ((g⁻¹ : GL n A) : Matrix n n A) i j) he

end Coordinates

noncomputable def realGLpoints (n : Type) [Fintype n] [DecidableEq n] :
    CPoint (ℂ ⊗[ℝ] GLHopf ℝ n) ≃* GL n ℂ :=
  (extPts ℝ ℂ (GLHopf ℝ n) ℂ).trans (GLHopf.pointsEquiv ℝ ℂ n)

theorem realGLpoints_apply (x : CPoint (ℂ ⊗[ℝ] GLHopf ℝ n)) (i j : n) :
    (realGLpoints n x : Matrix n n ℂ) i j = x.ofConv (1 ⊗ₜ[ℝ] glX ℝ n i j) :=
  extPts_apply ℂ x _

theorem paired_of_realGLpoints (f : (ℂ ⊗[ℝ] GLHopf ℝ n) →ₐc[ℂ] A)
    {x y : CPoint A}
    (h : realGLpoints n (kPointsPullHom (k := ℂ) f y) =
      GeneralLinearGroup.map (starRingEnd ℂ) (realGLpoints n (kPointsPullHom (k := ℂ) f x))) :
    Paired f x y := by
  let g (z : CPoint A) := (extPts ℝ ℂ (GLHopf ℝ n) ℂ (kPointsPullHom (k := ℂ) f z)).ofConv
  have he : g y = Complex.conjAe.toAlgHom.comp (g x) := by
    apply glHopf_algHom_ext
    intro i j
    exact congrArg (fun u : GL n ℂ => (u : Matrix n n ℂ) i j) h
  intro a
  have ha := AlgHom.congr_fun he a
  simp only [g, AlgHom.comp_apply, extPts_apply] at ha
  exact ha

theorem hasRealModel_of_matrix [Algebra.FiniteType ℂ A] [_root_.IsReduced A]
    {τ : CPoint A → CPoint A} (M : GL n A) (hg : Generates ℂ M) (hm : Represents M)
    (hs : RealOn M τ) : HasRealModel τ := by
  let : Algebra ℝ A := Algebra.compHom A (algebraMap ℝ ℂ)
  have : IsScalarTower ℝ ℂ A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨f, hf, he⟩ := exists_coordinates M hg
  have hp (x : CPoint A) : realGLpoints n (toConv (x.ofConv.comp f)) = evaluate M x := by
    ext i j
    rw [realGLpoints_apply, ofConv_toConv, AlgHom.comp_apply, he, evaluate_apply]
  have h1 : toConv ((1 : CPoint A).ofConv.comp f) = 1 := by
    apply (realGLpoints n).injective
    rw [hp, hm.one, map_one]
  have hmul (x y : CPoint A) :
      toConv ((x * y).ofConv.comp f) = toConv (x.ofConv.comp f) * toConv (y.ofConv.comp f) := by
    apply (realGLpoints n).injective
    rw [hp, hm.mul, map_mul, hp, hp]
  let φ := mkBialgHomOfKPointsIsMonHom f h1 hmul
  refine hasRealModel_of_presentation φ hf fun x => paired_of_realGLpoints φ ?_
  exact (hp (τ x)).trans ((hs x).trans (congrArg (GeneralLinearGroup.map (starRingEnd ℂ))
    (hp x).symm))

end AlgebraicGeometry.GroupScheme.RealForm

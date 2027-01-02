/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.ClassicalGroups
import AlgGroups.Foundations.Lie.GL
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Polynomial curves in a matrix group: tangent vectors, the Lie upper bound, identity component

Let `S ≤ GL_n(k)` be a subgroup and `I = matrixGroupIdeal k n S` the vanishing ideal of its
Zariski closure `G`. A *polynomial curve in `S` through `1`* is a matrix `γ` over `k[X]` with
`γ(0) = 1` and `γ(t) ∈ S` for all `t ∈ k`.

* `curveMap γ`: the `k`-algebra map `GLHopf k n → k[X]`, `f ↦ f(γ(X))`;
* `glOfMatrix_derivative_eq_zero_of_mem`: the tangent vector `γ'(0)` of such a curve lies in the Lie
  algebra of `G`: `glOfMatrix (γ'(0))` kills `I`;
* `glOfMatrix_matToGL`: for a polynomial `P` in the matrix entries,
  `D_X (P) = ∑ ∂P/∂x_ij (1) · X_ij`;
* `lie_upper_bound`: if a polynomial `P` in the matrix entries vanishes on `S`, then every
  `D ∈ Lie(G)` (a point derivation killing `I`) satisfies `∑ ∂P/∂x_ij (1) · D(x_ij) = 0`;
* `matrixIdentityIdeal k n S`: the Hopf ideal of the identity component `G°`, as an ideal of
  `GLHopf k n` (so that every later argument sees a quotient of `GLHopf k n`); `soIdeal q` is
  `matrixIdentityIdeal (oGroup q)`;
* `curveMap_eq_zero_of_mem_matrixIdentityIdeal`: every point `γ(t)` lies in `G°`.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open Polynomial

section Curves

variable (k : Type u) [Field k] (n : Type) [Fintype n] [DecidableEq n]

variable {k n}

/-- A polynomial curve through `1` with values in the subgroup `S ≤ GL_n(k)`. -/
structure IsCurveIn (S : Subgroup (Matrix.GeneralLinearGroup n k)) (γ : Matrix n n k[X]) : Prop where
  at_zero : γ.map (Polynomial.eval (0 : k)) = 1
  mem : ∀ t : k, ∃ g ∈ S, (g : Matrix n n k) = γ.map (Polynomial.eval t)

variable [IsAlgClosed k]

lemma IsCurveIn.isUnit_det {S : Subgroup (Matrix.GeneralLinearGroup n k)} {γ : Matrix n n k[X]}
    (h : IsCurveIn S γ) : IsUnit γ.det := by
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  by_contra hdeg
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
  obtain ⟨g, -, hg⟩ := h.mem t
  have h1 : IsUnit (g : Matrix n n k).det := Matrix.isUnit_det_of_invertible _
  have h2 : (γ.map (Polynomial.eval t)).det = Polynomial.eval t γ.det :=
    (RingHom.map_det (Polynomial.evalRingHom t) γ).symm
  rw [hg, h2, ht.eq_zero] at h1
  exact not_isUnit_zero h1

/-- The `k`-algebra map `GLHopf k n → k[X]`, `f ↦ f(γ(X))`, of a polynomial curve with invertible
determinant. -/
noncomputable def curveMap (γ : Matrix n n k[X]) (hu : IsUnit γ.det) : GLHopf k n →ₐ[k] k[X] :=
  glLift k n (MvPolynomial.aeval fun p : n × n => γ p.1 p.2)
    (by
      have : (MvPolynomial.aeval fun p : n × n => γ p.1 p.2 : MatBialg k n →ₐ[k] k[X])
          (detPoly k n) = γ.det := by
        calc _ = ((MvPolynomial.aeval fun p : n × n => γ p.1 p.2 :
              MatBialg k n →ₐ[k] k[X]).toRingHom.mapMatrix (genericMatrix k n)).det :=
              (RingHom.map_det _ _)
          _ = γ.det := by congr 1; ext i j; simp [genericMatrix]
      rw [this]; exact hu)

variable {γ : Matrix n n k[X]} {hu : IsUnit γ.det}

omit [IsAlgClosed k] in
@[simp]
lemma curveMap_glX (i j : n) : curveMap γ hu (glX k n i j) = γ i j := by
  simp [curveMap, glX]

lemma eval_curveMap
    {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    [IsAlgClosed k] {γ : Matrix n n k[X]} {hu : IsUnit γ.det}
    (t : k) (g : Matrix.GeneralLinearGroup n k)
    (hg : (g : Matrix n n k) = γ.map (Polynomial.eval t)) (f : GLHopf k n) :
    Polynomial.eval t (curveMap γ hu f) =
      ((GLHopf.pointsEquiv k k n).symm g).ofConv f := by
  have key : ((Polynomial.aeval t : k[X] →ₐ[k] k)).comp (curveMap γ hu) =
      ((GLHopf.pointsEquiv k k n).symm g).ofConv := by
    apply glHopf_algHom_ext k n
    intro i j
    have hval : ((GLHopf.pointsEquiv k k n).symm g).ofConv (glX k n i j) =
        (g : Matrix n n k) i j :=
      congrArg (fun g : Matrix.GeneralLinearGroup n k => (g : Matrix n n k) i j)
        (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv k k n) g)
    rw [hval, hg]
    simp
  simpa using AlgHom.congr_fun key f

/-- Every polynomial curve in `S` is annihilated by the vanishing ideal of `S`:
`f(γ(X)) = 0` for `f ∈ I(S)`. -/
lemma curveMap_eq_zero_of_mem {S : Subgroup (Matrix.GeneralLinearGroup n k)}
    (h : IsCurveIn S γ) {f : GLHopf k n} (hf : f ∈ matrixGroupIdeal k n S) :
    curveMap γ h.isUnit_det f = 0 := by
  apply Polynomial.funext
  intro t
  obtain ⟨g, hgS, hg⟩ := h.mem t
  rw [eval_curveMap t g hg]
  exact (mem_vanishingIdeal_iff k _ _ f).mp hf _ ⟨g, hgS, rfl⟩

/-- The counit of `GLHopf k n` on `f` is `f(1)`; for a curve with `γ(0) = 1`, it is `f(γ(0))`. -/
lemma counit_eq_eval_curveMap
    {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    [IsAlgClosed k] {γ : Matrix n n k[X]} {hu : IsUnit γ.det}
    (h0 : γ.map (Polynomial.eval (0 : k)) = 1) (f : GLHopf k n) :
    Coalgebra.counit (R := k) f = Polynomial.eval 0 (curveMap γ hu f) := by
  have key : (Polynomial.aeval (0 : k) : k[X] →ₐ[k] k).comp (curveMap γ hu) =
      Bialgebra.counitAlgHom k (GLHopf k n) := by
    apply glHopf_algHom_ext k n
    intro i j
    have := congrFun (congrFun h0 i) j
    simp only [Matrix.map_apply, Matrix.one_apply] at this
    change _ = glCounit k n (glX k n i j)
    rw [glCounit_glX]
    simp [this]
  simpa using (AlgHom.congr_fun key f).symm

/-- The point derivation `f ↦ (f ∘ γ)'(0)` of a polynomial curve through `1`. -/
noncomputable def curveDeriv (h0 : γ.map (Polynomial.eval (0 : k)) = 1) :
    PointDerivation k (GLHopf k n) where
  toLinearMap :=
    { toFun := fun f => Polynomial.eval 0 (Polynomial.derivative (curveMap γ hu f))
      map_add' := by intro f g; simp
      map_smul' := by intro c f; simp }
  leibniz a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul]
    rw [counit_eq_eval_curveMap (hu := hu) h0 a, counit_eq_eval_curveMap (hu := hu) h0 b]
    ring

/-- The tangent vector of a polynomial curve through `1` is the point derivation `glOfMatrix γ'(0)`. -/
lemma curveDeriv_eq (h0 : γ.map (Polynomial.eval (0 : k)) = 1) :
    curveDeriv (hu := hu) h0 =
      PointDerivation.glOfMatrix
        (Matrix.of fun i j => Polynomial.eval 0 (Polynomial.derivative (γ i j))) := by
  apply PointDerivation.glToMatrix_injective
  rw [PointDerivation.glToMatrix_glOfMatrix]
  ext i j
  show Polynomial.eval 0 (Polynomial.derivative (curveMap γ hu (glX k n i j))) = _
  simp

variable {S : Subgroup (Matrix.GeneralLinearGroup n k)}

/-- **Tangent vectors of curves lie in the Lie algebra.** If `γ` is a polynomial curve in `S`
through `1`, then the point derivation `glOfMatrix γ'(0)` kills the vanishing ideal of `S`. -/
theorem glOfMatrix_derivative_eq_zero_of_mem (h : IsCurveIn S γ) {f : GLHopf k n}
    (hf : f ∈ matrixGroupIdeal k n S) :
    PointDerivation.glOfMatrix
      (Matrix.of fun i j => Polynomial.eval 0 (Polynomial.derivative (γ i j))) f = 0 := by
  rw [← curveDeriv_eq (hu := h.isUnit_det) h.at_zero]
  change Polynomial.eval 0 (Polynomial.derivative (curveMap γ h.isUnit_det f)) = 0
  rw [curveMap_eq_zero_of_mem h hf]; simp

end Curves

section Upper

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

lemma counit_matToGL (P : MvPolynomial (n × n) k) :
    Coalgebra.counit (R := k) (matToGL k n P) =
      MvPolynomial.eval (fun q : n × n => (1 : Matrix n n k) q.1 q.2) P := by
  have key : (Bialgebra.counitAlgHom k (GLHopf k n)).comp (matToGL k n) =
      MvPolynomial.aeval (fun q : n × n => (1 : Matrix n n k) q.1 q.2) := by
    apply MvPolynomial.algHom_ext
    intro q
    change glCounit k n (glX k n q.1 q.2) = _
    rw [glCounit_glX]; simp [Matrix.one_apply]
  have := AlgHom.congr_fun key P
  simpa using this

/-- **Lie upper bound, universal form.** For a polynomial `P` in the matrix entries,
`D_X(P) = ∑ ∂P/∂x_ij (1) · X_ij`, where `D_X = glOfMatrix X`. -/
theorem glOfMatrix_matToGL (X : Matrix n n k) (P : MvPolynomial (n × n) k) :
    PointDerivation.glOfMatrix X (matToGL k n P) =
      ∑ q : n × n, MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2)
        (MvPolynomial.pderiv q P) * X q.1 q.2 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : matToGL k n (MvPolynomial.C a) = algebraMap k (GLHopf k n) a := rfl
    rw [this, PointDerivation.apply_algebraMap]
    simp
  | add p q hp hq =>
    rw [map_add (matToGL k n), map_add, hp, hq]
    simp only [map_add, Finset.sum_add_distrib, add_mul]
  | mul_X p q hp =>
    have hq : PointDerivation.glOfMatrix X (glX k n q.1 q.2) = X q.1 q.2 := by
      have := congrFun (congrFun (PointDerivation.glToMatrix_glOfMatrix X) q.1) q.2
      simpa using this
    rw [map_mul, PointDerivation.apply_mul, hp, hq]
    have hc : Coalgebra.counit (R := k) (matToGL k n p) =
        MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2) p :=
      counit_matToGL p
    have hcq : Coalgebra.counit (R := k) (matToGL k n (MvPolynomial.X q)) =
        (1 : Matrix n n k) q.1 q.2 := by
      rw [counit_matToGL]; simp
    change _ = _ at hc
    rw [show matToGL k n (MvPolynomial.X q) = glX k n q.1 q.2 from rfl] at hcq
    rw [hc, hcq]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
      add_mul, Finset.sum_add_distrib, MvPolynomial.eval_X]
    have h1 : ∑ x : n × n, MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2) p *
        MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2)
          ((Pi.single x 1 : (n × n) → MvPolynomial (n × n) k) q) * X x.1 x.2 =
        MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2) p * X q.1 q.2 := by
      simp [Pi.single_apply, apply_ite]
    rw [h1, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- **Lie upper bound.** If a polynomial `P` in the matrix entries vanishes on `S`, then every
point derivation `D` of `GLHopf k n` killing the vanishing ideal of `S` (an element of `Lie G`) has
`∑ ∂P/∂x_ij (1) · D(x_ij) = 0`. -/
theorem lie_upper_bound (S : Subgroup (Matrix.GeneralLinearGroup n k)) (P : MvPolynomial (n × n) k)
    (hP : ∀ g ∈ S, MvPolynomial.eval (fun q : n × n => (g : Matrix n n k) q.1 q.2) P = 0)
    (D : PointDerivation k (GLHopf k n)) (hD : ∀ x ∈ matrixGroupIdeal k n S, D x = 0) :
    ∑ q : n × n, MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2)
      (MvPolynomial.pderiv q P) * PointDerivation.glToMatrix D q.1 q.2 = 0 := by
  have hmem : matToGL k n P ∈ matrixGroupIdeal k n S := by
    rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
    rintro g' ⟨g, hg, rfl⟩
    have key : (((GLHopf.pointsEquiv k k n).symm
        (g : Matrix.GeneralLinearGroup n k)).ofConv).comp (matToGL k n) =
        MvPolynomial.aeval (fun q : n × n => (g : Matrix n n k) q.1 q.2) := by
      apply MvPolynomial.algHom_ext
      intro q
      have hval : ((GLHopf.pointsEquiv k k n).symm g).ofConv (glX k n q.1 q.2) =
          (g : Matrix n n k) q.1 q.2 :=
        congrArg (fun g : Matrix.GeneralLinearGroup n k => (g : Matrix n n k) q.1 q.2)
          (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv k k n) g)
      rw [MvPolynomial.aeval_X]
      exact hval
    have := AlgHom.congr_fun key P
    simp only [AlgHom.comp_apply] at this
    change ((GLHopf.pointsEquiv k k n).symm g).ofConv (matToGL k n P) = 0
    rw [this]
    simpa using hP g hg
  have hD' : D = PointDerivation.glOfMatrix (PointDerivation.glToMatrix D) :=
    PointDerivation.glToMatrix_injective (by rw [PointDerivation.glToMatrix_glOfMatrix])
  have := hD _ hmem
  have h2 := glOfMatrix_matToGL (PointDerivation.glToMatrix D) P
  rw [← hD'] at h2
  rw [h2] at this
  exact this

end Upper

section IdentityComponent

variable (k : Type u) [Field k] [IsAlgClosed k] (n : Type) [Fintype n] [DecidableEq n]

/-- The Hopf ideal of the identity component `G°` of the Zariski closure `G` of `S ≤ GL_n(k)`, as
an ideal of `GLHopf k n`: the kernel of `GLHopf k n → (GLHopf k n ⧸ I(G)) ⧸ I(G)°`.
This is the convention for `soIdeal`: every connected classical group is a quotient of `GLHopf`
by such an ideal. -/
noncomputable def matrixIdentityIdeal (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    Ideal (GLHopf k n) :=
  RingHom.ker
    ((Bialgebra.Quotient.mkBialgHom (R := k)
        (identityComponentIdeal k (GLHopf k n ⧸ matrixGroupIdeal k n S))).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (matrixGroupIdeal k n S))).toAlgHom.toRingHom

instance isHopfIdeal_matrixIdentityIdeal (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    (matrixIdentityIdeal k n S).IsHopfIdeal k :=
  isHopfIdeal_ker_bialgHom _

/-- `soIdeal q` is the identity-component ideal of `O(V, q)`. -/
lemma soIdeal_eq_matrixIdentityIdeal (q : QuadraticForm k (n → k)) :
    soIdeal k n q = matrixIdentityIdeal k n (oGroup k n q) := rfl

lemma matrixGroupIdeal_le_matrixIdentityIdeal (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    matrixGroupIdeal k n S ≤ matrixIdentityIdeal k n S := by
  intro f hf
  change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
  simp

variable {k n}
variable {S : Subgroup (Matrix.GeneralLinearGroup n k)} {γ : Matrix n n k[X]}

/-- **Curves lie in the identity component.** If `γ` is a polynomial curve in `S` through `1`, then
`f(γ(X)) = 0` for every `f` in the ideal of `G°`; equivalently every point `γ(t)` lies in `G°`
(the image of the connected `𝔸¹` is connected and contains `1`). -/
theorem curveMap_eq_zero_of_mem_matrixIdentityIdeal (h : IsCurveIn S γ) {f : GLHopf k n}
    (hf : f ∈ matrixIdentityIdeal k n S) : curveMap γ h.isUnit_det f = 0 := by
  set I := matrixGroupIdeal k n S
  let φ : (GLHopf k n ⧸ I) →ₐ[k] k[X] :=
    Ideal.Quotient.liftₐ I (curveMap γ h.isUnit_det) (fun a ha => curveMap_eq_zero_of_mem h ha)
  have hq : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hple⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (GLHopf k n ⧸ I)))
    (J := RingHom.ker φ.toRingHom) bot_le
  have hcounit : RingHom.ker φ.toRingHom ≤
      RingHom.ker (Bialgebra.counitAlgHom k (GLHopf k n ⧸ I)).toRingHom := by
    intro a ha
    obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : curveMap γ h.isUnit_det f' = 0 := ha
    have h2 := counit_eq_eval_curveMap (hu := h.isUnit_det) h.at_zero f'
    rw [h1] at h2
    have h3 : Coalgebra.counit (R := k) (Ideal.Quotient.mk I f') =
        Coalgebra.counit (R := k) f' :=
      LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) I).counit_comp f'
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk I f') = 0
    rw [h3, h2]; simp
  have hpeq := eq_identityComponentIdeal_of_mem_minimalPrimes k _ hp (hple.trans hcounit)
  have hf' : Ideal.Quotient.mk I f ∈ identityComponentIdeal k (GLHopf k n ⧸ I) := by
    have : Ideal.Quotient.mk (identityComponentIdeal k (GLHopf k n ⧸ I)) (Ideal.Quotient.mk I f)
        = 0 := hf
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  rw [← hpeq] at hf'
  exact hple hf'

end IdentityComponent

end GroupScheme

end AlgebraicGeometry

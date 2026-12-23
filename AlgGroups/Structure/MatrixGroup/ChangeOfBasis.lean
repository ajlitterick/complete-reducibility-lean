/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.BialgEquivTransport
import AlgGroups.Foundations.MatrixGroup.Curves

/-!
# Change of basis for closed subgroups of `GL_n`

Let `P` (of size `m × n`) and `Q` (of size `n × m`) be mutually inverse matrices over an
algebraically closed field `k`.

* `conjGL P Q`: the isomorphism `GL_m(k) ≃* GL_n(k)`, `g ↦ Q g P`.
* `glChange P Q`: the bialgebra isomorphism `GLHopf k n ≃ₐc[k] GLHopf k m` inducing it.
* `mem_matrixGroupIdeal_glChange_iff`, `mem_matrixIdentityIdeal_glChange_iff`: if `conjGL` carries
  `S' ≤ GL_m(k)` to `S ≤ GL_n(k)`, then `glChange` carries the ideal of the Zariski closure of `S` (of
  its identity component) to that of `S'`.
* `mem_identityComponentIdeal_bialgEquiv_iff`: a bialgebra isomorphism preserves the ideal of the
  identity component.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k]

section IdentityComponent

variable [IsAlgClosed k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

/-- A bialgebra isomorphism preserves the ideal of the identity component. -/
theorem mem_identityComponentIdeal_bialgEquiv_iff (e : A ≃ₐc[k] B) (a : A) :
    a ∈ identityComponentIdeal k A ↔ e a ∈ identityComponentIdeal k B := by
  have h : Ideal.comap (e.toAlgEquiv.toRingEquiv).toRingHom (identityComponentIdeal k B) =
      identityComponentIdeal k A := by
    have hB := identityComponentIdeal_mem_minimalPrimes k B
    refine eq_identityComponentIdeal_of_mem_minimalPrimes k A
      ⟨⟨inferInstance, bot_le⟩, fun r hr hrle x hx => ?_⟩ fun x hx => ?_
    · have : r.IsPrime := hr.1
      have h2 : Ideal.comap (e.toAlgEquiv.toRingEquiv.symm).toRingHom r ≤
          identityComponentIdeal k B := fun y hy => by
        have h3 : e (e.symm y) ∈ identityComponentIdeal k B := hrle hy
        rwa [e.apply_symm_apply] at h3
      have h4 : e.symm (e x) ∈ r := hB.2 ⟨inferInstance, bot_le⟩ h2 hx
      rwa [e.symm_apply_apply] at h4
    have h1 : Coalgebra.counit (R := k) (e x) = 0 := identityComponentIdeal_le_ker_counit k B hx
    exact (LinearMap.congr_fun e.toBialgHom.counit_comp x).symm.trans h1
  rw [← h]; rfl

end IdentityComponent

section Change

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {P : Matrix m n k} {Q : Matrix n m k} (hPQ : P * Q = 1) (hQP : Q * P = 1)

/-- The isomorphism `GL_m(k) ≃* GL_n(k)`, `g ↦ Q g P`, for mutually inverse `P` and `Q`. -/
def conjGL : Matrix.GeneralLinearGroup m k ≃* Matrix.GeneralLinearGroup n k where
  toFun g := ⟨Q * g.1 * P, Q * g⁻¹.1 * P, by
    rw [show Q * g.1 * P * (Q * g⁻¹.1 * P) = Q * (g.1 * (P * Q) * g⁻¹.1) * P by
      simp only [Matrix.mul_assoc], hPQ, Matrix.mul_one, Units.mul_inv, Matrix.mul_one, hQP], by
    rw [show Q * g⁻¹.1 * P * (Q * g.1 * P) = Q * (g⁻¹.1 * (P * Q) * g.1) * P by
      simp only [Matrix.mul_assoc], hPQ, Matrix.mul_one, Units.inv_mul, Matrix.mul_one, hQP]⟩
  invFun g := ⟨P * g.1 * Q, P * g⁻¹.1 * Q, by
    rw [show P * g.1 * Q * (P * g⁻¹.1 * Q) = P * (g.1 * (Q * P) * g⁻¹.1) * Q by
      simp only [Matrix.mul_assoc], hQP, Matrix.mul_one, Units.mul_inv, Matrix.mul_one, hPQ], by
    rw [show P * g⁻¹.1 * Q * (P * g.1 * Q) = P * (g⁻¹.1 * (Q * P) * g.1) * Q by
      simp only [Matrix.mul_assoc], hQP, Matrix.mul_one, Units.inv_mul, Matrix.mul_one, hPQ]⟩
  left_inv g := by
    apply Units.ext
    change P * (Q * g.1 * P) * Q = g.1
    rw [show P * (Q * g.1 * P) * Q = (P * Q) * g.1 * (P * Q) by simp only [Matrix.mul_assoc], hPQ,
      Matrix.one_mul, Matrix.mul_one]
  right_inv g := by
    apply Units.ext
    change Q * (P * g.1 * Q) * P = g.1
    rw [show Q * (P * g.1 * Q) * P = (Q * P) * g.1 * (Q * P) by simp only [Matrix.mul_assoc], hQP,
      Matrix.one_mul, Matrix.mul_one]
  map_mul' g h := by
    apply Units.ext
    change Q * (g.1 * h.1) * P = Q * g.1 * P * (Q * h.1 * P)
    rw [show Q * g.1 * P * (Q * h.1 * P) = Q * (g.1 * (P * Q) * h.1) * P by
      simp only [Matrix.mul_assoc], hPQ, Matrix.mul_one]

@[simp] lemma conjGL_coe (g : Matrix.GeneralLinearGroup m k) :
    (conjGL hPQ hQP g : Matrix n n k) = Q * (g : Matrix m m k) * P := rfl

@[simp] lemma conjGL_symm_coe (g : Matrix.GeneralLinearGroup n k) :
    ((conjGL hPQ hQP).symm g : Matrix m m k) = P * (g : Matrix n n k) * Q := rfl

variable (P Q) in
/-- The generic matrix `Q X P` over `GLHopf k m`. -/
noncomputable def changeMatrix : Matrix n n (GLHopf k m) :=
  Q.map (algebraMap k _) * glGenericMatrix k m * P.map (algebraMap k _)

include hPQ hQP in
lemma isUnit_det_changeMatrix : IsUnit (changeMatrix P Q).det := by
  refine Matrix.isUnit_det_of_right_inverse
    (B := Q.map (algebraMap k (GLHopf k m)) * glInvMatrix k m * P.map (algebraMap k (GLHopf k m))) ?_
  have h1 : P.map (algebraMap k (GLHopf k m)) * Q.map (algebraMap k (GLHopf k m)) = 1 := by
    rw [← Matrix.map_mul, hPQ]; simp
  have h2 : Q.map (algebraMap k (GLHopf k m)) * P.map (algebraMap k (GLHopf k m)) = 1 := by
    rw [← Matrix.map_mul, hQP]; simp
  rw [changeMatrix, show ∀ (q : Matrix n m (GLHopf k m)) (x y : Matrix m m (GLHopf k m))
      (p : Matrix m n (GLHopf k m)), q * x * p * (q * y * p) = q * (x * (p * q) * y) * p from
      fun q x y p => by simp only [Matrix.mul_assoc], h1, Matrix.mul_one,
    glGenericMatrix_mul_glInvMatrix, Matrix.mul_one, h2]

/-- The algebra map `GLHopf k n → GLHopf k m` with `X ↦ Q X P`. -/
noncomputable def glChangeAlgHom : GLHopf k n →ₐ[k] GLHopf k m :=
  glLift k n (MvPolynomial.aeval fun p : n × n => changeMatrix P Q p.1 p.2) (by
    have : (MvPolynomial.aeval (fun p : n × n => changeMatrix P Q p.1 p.2) :
        MatBialg k n →ₐ[k] GLHopf k m) (detPoly k n) = (changeMatrix P Q).det := by
      calc _ = ((MvPolynomial.aeval (fun p : n × n => changeMatrix P Q p.1 p.2) :
            MatBialg k n →ₐ[k] GLHopf k m).toRingHom.mapMatrix (genericMatrix k n)).det :=
            RingHom.map_det _ _
        _ = (changeMatrix P Q).det := by congr 1; ext i j; simp [genericMatrix]
    rw [this]; exact isUnit_det_changeMatrix hPQ hQP)

lemma glChangeAlgHom_glX (i j : n) :
    glChangeAlgHom hPQ hQP (glX k n i j) = changeMatrix P Q i j := by
  simp [glChangeAlgHom, glX]

lemma algHom_glChangeAlgHom_glX (x : GLHopf k m →ₐ[k] k) (i j : n) :
    x (glChangeAlgHom hPQ hQP (glX k n i j)) =
      (Q * (Matrix.of fun a b => x (glX k m a b)) * P) i j := by
  rw [glChangeAlgHom_glX]
  simp only [changeMatrix, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes,
    Matrix.of_apply]
  rfl

/-- On points, `glChangeAlgHom` is `g ↦ Q g P`. -/
lemma pointsEquiv_comp_glChangeAlgHom (x : WithConv (GLHopf k m →ₐ[k] k)) :
    GLHopf.pointsEquiv k k n (WithConv.toConv (x.ofConv.comp (glChangeAlgHom hPQ hQP))) =
      conjGL hPQ hQP (GLHopf.pointsEquiv k k m x) := by
  apply Units.ext
  ext i j
  exact algHom_glChangeAlgHom_glX hPQ hQP x.ofConv i j

variable [IsAlgClosed k]

/-- The bialgebra map `GLHopf k n → GLHopf k m` with `X ↦ Q X P`. -/
noncomputable def glChangeHom : GLHopf k n →ₐc[k] GLHopf k m :=
  mkBialgHomOfKPointsIsMonHom (glChangeAlgHom hPQ hQP)
    (by
      apply (GLHopf.pointsEquiv k k n).injective
      rw [pointsEquiv_comp_glChangeAlgHom, map_one, map_one, map_one])
    (fun x y => by
      apply (GLHopf.pointsEquiv k k n).injective
      rw [map_mul, pointsEquiv_comp_glChangeAlgHom, pointsEquiv_comp_glChangeAlgHom,
        pointsEquiv_comp_glChangeAlgHom, map_mul, map_mul])

lemma glChangeHom_comp :
    (glChangeHom hPQ hQP).comp (glChangeHom hQP hPQ) = BialgHom.id k (GLHopf k m) := by
  apply BialgHom.ext
  intro a
  rw [← sub_eq_zero]
  refine IsNilpotent.eq_zero (isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  have h : WithConv.toConv ((φ.comp (glChangeAlgHom hPQ hQP)).comp (glChangeAlgHom hQP hPQ)) =
      WithConv.toConv φ := by
    apply (GLHopf.pointsEquiv k k m).injective
    have h1 := pointsEquiv_comp_glChangeAlgHom hQP hPQ
      (WithConv.toConv (φ.comp (glChangeAlgHom hPQ hQP)))
    have h2 := pointsEquiv_comp_glChangeAlgHom hPQ hQP (WithConv.toConv φ)
    refine h1.trans ?_
    refine (congrArg _ h2).trans ?_
    exact (conjGL hPQ hQP).symm_apply_apply _
  exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a

/-- **Change of basis** as a bialgebra isomorphism `GLHopf k n ≃ₐc[k] GLHopf k m`, `X ↦ Q X P`. -/
noncomputable def glChange : GLHopf k n ≃ₐc[k] GLHopf k m :=
  BialgEquiv.ofBialgHom (glChangeHom hPQ hQP) (glChangeHom hQP hPQ) (glChangeHom_comp hPQ hQP)
    (glChangeHom_comp hQP hPQ)

/-- The value of `glChange a` at `g ∈ GL_m(k)` is the value of `a` at `Q g P`. -/
lemma ofConv_glChange (g : Matrix.GeneralLinearGroup m k) (a : GLHopf k n) :
    ((GLHopf.pointsEquiv k k m).symm g).ofConv (glChange hPQ hQP a) =
      ((GLHopf.pointsEquiv k k n).symm (conjGL hPQ hQP g)).ofConv a := by
  have h : WithConv.toConv (((GLHopf.pointsEquiv k k m).symm g).ofConv.comp
      (glChangeAlgHom hPQ hQP)) = (GLHopf.pointsEquiv k k n).symm (conjGL hPQ hQP g) := by
    apply (GLHopf.pointsEquiv k k n).injective
    rw [pointsEquiv_comp_glChangeAlgHom, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a

variable {S : Subgroup (Matrix.GeneralLinearGroup n k)}
  {S' : Subgroup (Matrix.GeneralLinearGroup m k)}

/-- If `g ↦ Q g P` carries `S'` to `S`, then `glChange` carries the ideal of the Zariski closure of `S`
to that of `S'`. -/
theorem mem_matrixGroupIdeal_glChange_iff (h : ∀ g, g ∈ S' ↔ conjGL hPQ hQP g ∈ S)
    (a : GLHopf k n) :
    a ∈ matrixGroupIdeal k n S ↔ glChange hPQ hQP a ∈ matrixGroupIdeal k m S' := by
  rw [matrixGroupIdeal, matrixGroupIdeal, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  constructor
  · rintro ha _ ⟨g, hg, rfl⟩
    exact (ofConv_glChange hPQ hQP g a).trans (ha _ ⟨_, (h g).1 hg, rfl⟩)
  · rintro ha _ ⟨g, hg, rfl⟩
    have h1 := ha _ ⟨(conjGL hPQ hQP).symm g, (h _).2 (by simpa using hg), rfl⟩
    have h2 := (ofConv_glChange hPQ hQP ((conjGL hPQ hQP).symm g) a).symm.trans h1
    rwa [MulEquiv.apply_symm_apply] at h2

/-- If `g ↦ Q g P` carries `S'` to `S`, then `glChange` carries the ideal of the identity component of
the Zariski closure of `S` to that of `S'`. -/
theorem mem_matrixIdentityIdeal_glChange_iff (h : ∀ g, g ∈ S' ↔ conjGL hPQ hQP g ∈ S)
    (a : GLHopf k n) :
    a ∈ matrixIdentityIdeal k n S ↔ glChange hPQ hQP a ∈ matrixIdentityIdeal k m S' := by
  let E := quotEquivOfIff (glChange hPQ hQP) (matrixGroupIdeal k n S) (matrixGroupIdeal k m S')
    (mem_matrixGroupIdeal_glChange_iff hPQ hQP h)
  have h1 : ∀ (l : Type) [Fintype l] [DecidableEq l]
      (R : Subgroup (Matrix.GeneralLinearGroup l k)) (b : GLHopf k l),
      b ∈ matrixIdentityIdeal k l R ↔ Ideal.Quotient.mk (matrixGroupIdeal k l R) b ∈
        identityComponentIdeal k (GLHopf k l ⧸ matrixGroupIdeal k l R) := fun l _ _ R b =>
    Ideal.Quotient.eq_zero_iff_mem
  rw [h1, h1, mem_identityComponentIdeal_bialgEquiv_iff E]
  rfl

end Change

end GroupScheme
end AlgebraicGeometry

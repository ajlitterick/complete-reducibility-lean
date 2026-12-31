import Mathlib.LinearAlgebra.QuadraticForm.Basis
import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.Classical.OrthogonalMaxTorus
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # Equations for the classical matrix groups in arbitrary coordinates -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

variable (B : LinearMap.BilinForm k (n → k)) (Q : QuadraticForm k (n → k))

/-- The universal value of the bilinear form on two transformed vectors. -/
noncomputable def pairFunction (v w : n → k) : GLHopf k n :=
  ∑ i, ∑ j, Orth.linForm k i v * (Orth.linForm k j w *
    algebraMap k _ (B (Pi.single i 1) (Pi.single j 1)))

lemma pairFunction_eval (g : Matrix.GeneralLinearGroup n k) (v w : n → k) :
    (GLHopf.glPoint g).ofConv (pairFunction B v w) = B (g.val.mulVec v) (g.val.mulVec w) := by
  simp only [pairFunction, map_sum, map_mul, Orth.ofConv_linForm, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]
  have he (x : n → k) : ∑ i, x i • Pi.single i (1 : k) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← he (g.val.mulVec v), ← he (g.val.mulVec w)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

lemma kills_spIdeal_iff (g : Matrix.GeneralLinearGroup n k) :
    KillsIdeal k _ (spIdeal k n B) (GLHopf.glPoint g) ↔
      ∀ v w, B (g.val.mulVec v) (g.val.mulVec w) = B v w := by
  constructor
  · intro h v w
    let p := pairFunction B v w - algebraMap k _ (B v w)
    have hp : p ∈ spIdeal k n B := by
      rw [spIdeal, matrixGroupIdeal, mem_vanishingIdeal_iff]
      rintro _ ⟨x, hx, rfl⟩
      change (GLHopf.glPoint x).ofConv p = 0
      have he : B (x.val.mulVec v) (x.val.mulVec w) = B v w := hx ![v,w]
      simp [p, pairFunction_eval, he]
    simpa [p, pairFunction_eval, sub_eq_zero] using h _ hp
  · intro h
    exact killsIdeal_matrixGroupIdeal_of_mem (S := spGroup k n B)
      (g := g) (fun v => h (v 0) (v 1))

/-- Use a triangular bilinear lift of Q. In particular, do not divide
the polar form by two. -/
lemma kills_oIdeal_iff [LinearOrder n] (g : Matrix.GeneralLinearGroup n k) :
    KillsIdeal k _ (oIdeal k n Q) (GLHopf.glPoint g) ↔
      ∀ v, Q (g.val.mulVec v) = Q v := by
  rw [← Orth.mem_oGroup_iff]
  refine ⟨?_, killsIdeal_matrixGroupIdeal_of_mem⟩
  let b := Pi.basisFun k n
  refine Orth.mem_oGroup_of_kills_oIdeal k Q
    (fun v => pairFunction (Q.toBilin b) v v - algebraMap k _ (Q v)) ?_ g
  intro x v
  rw [map_sub, pairFunction_eval, ← LinearMap.BilinMap.toQuadraticMap_apply,
    QuadraticMap.toQuadraticMap_toBilin, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]

lemma cochar_mem_identity_quotient [IsAlgClosed k] {A : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k]
    {c : Cocharacter k (Spec[k] A)} (h : CocharFactorsThrough I c)
    (x : A) (hx : Ideal.Quotient.mk I x ∈ identityComponentIdeal k (A ⧸ I)) :
    cocharAlg k c x = 0 := by
  rw [← cocharAlg_cocharRestrict I c h x]
  have hc :=
    cocharFactorsThrough_identityComponentIdeal' (k := k) (A := A ⧸ I) (cocharRestrict I c h)
  exact hc (Ideal.Quotient.mk I x) hx

/-- A cocharacter factors through O exactly when it factors through SO,
defined by the identity component, also in characteristic two. -/
theorem cochar_soIdeal_iff [IsAlgClosed k] (c : Cocharacter k (Spec[k] (GLHopf k n))) :
    CocharFactorsThrough (soIdeal k n Q) c ↔ CocharFactorsThrough (oIdeal k n Q) c := by
  constructor
  · exact fun h x hx => h x (matrixGroupIdeal_le_matrixIdentityIdeal k n (oGroup k n Q) hx)
  · intro h x hx
    let I := oIdeal k n Q
    have hm : Ideal.Quotient.mk I x ∈ identityComponentIdeal k (GLHopf k n ⧸ I) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact cochar_mem_identity_quotient I h x hm

end AlgebraicGeometry.GroupScheme.«GL»

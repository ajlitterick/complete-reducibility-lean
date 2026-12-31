import AlgGroups.Structure.GIT.TuplePolynomials
import AlgGroups.Structure.Kempf.KempfTheorem
import AlgGroups.Structure.Lie.WeightProjection

/-! # The limit action on each graded piece

Comparing the matrix coefficients of the cocharacter orbit with their
polynomial extensions shows that elements of the parabolic preserve
the decreasing weight filtration. On the associated graded space their
action agrees with that of their images in the Levi. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "D₀" => PointDerivation k A
local notation:max "P" c:max i:max => pdWeightProj c i
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

variable (c : Cocharacter k (Spec[k] A)) [Algebra.FiniteType k A] [IsAlgClosed k] [_root_.IsReduced A]

-- A matrix coefficient of the conjugate of x by the cocharacter is
-- polynomial at zero. On a weight vector, comparison with its monomial
-- expression eliminates the lower weights and identifies the diagonal.
private theorem graded_homogeneous {x : Pt A} (hx : x ∈ parSubgroup k k c)
    (i j : ℤ) (hij : i ≤ j) (D : D₀) (hD : D ∈ dynWeightSpace c j) :
    P c i (Ad x D) = Ad (limitMapPoints c ⟨x,hx⟩) (P c i D) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  obtain ⟨a,ha⟩ := isRationalRep_Ad (k := k) (A := A) (f.comp (P c i)) D
  obtain ⟨q,hq,hz⟩ := exists_polynomial_tupleFun c (coord_mem_tupleFun () a)
    (fun _ => x) (fun _ => hx)
  let y := limitMapPoints c ⟨x,hx⟩
  have h (t : kˣ) :
      f (P c i (Ad x D)) * (t : k)^i = (t : k)^j * q.eval (t : k) := by
    let g := cocharEval (k := k) c t
    have he : Ad g (Ad x D) = Ad (g * x * g⁻¹) (Ad g D) := by
      change (Ad g * Ad x) D = (Ad (g * x * g⁻¹) * Ad g) D
      rw [← map_mul,← map_mul,inv_mul_cancel_right]
    have hweight : Ad g D = (t : k)^j • D := by
      apply sub_eq_zero.mp
      apply eq_zero_of_forall_pdWeightProj_eq_zero c
      intro n
      obtain ⟨E,rfl⟩ := hD
      rw [map_sub, map_smul, pdWeightProj_Ad_cocharEval, pdWeightProj_comp]
      split_ifs with e
      · rw [e,sub_self]
      · rw [smul_zero,smul_zero,sub_self]
    rw [hweight] at he
    have eq := congrArg (fun z => f (P c i z)) he
    dsimp only [g] at eq
    rw [pdWeightProj_Ad_cocharEval,
      map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
    rw [mul_comm,eq]
    exact congrArg ((t : k)^j * ·) ((ha _).trans (hq t))
  rw [map_sub,sub_eq_zero]
  rcases hij.eq_or_lt with rfl | hlt
  · have he : Polynomial.C (f (P c i (Ad x D))) = q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.finite_singleton (0 : k)).infinite_compl.mono
      intro t ht
      rw [Set.mem_ofPred_eq,Polynomial.eval_C]
      exact mul_left_cancel₀ (zpow_ne_zero i ht) ((mul_comm _ _).trans (h (Units.mk0 t ht)))
    rw [← pdWeightProj_Ad (limitMapPoints_mem_leviSubgroup c ⟨x,hx⟩)]
    have ev := congrArg (Polynomial.eval (0 : k)) he
    rw [Polynomial.eval_C] at ev
    have hy := ha y
    change f (P c i (Ad y D)) = y.ofConv a at hy
    exact ev.trans (hy.trans hz).symm
  · have hzero : f (P c i (Ad x D)) = 0 := by
      by_contra hn
      exact hlt.not_ge (le_of_forall_mul_zpow_eq hn h)
    obtain ⟨E,rfl⟩ := hD
    rw [hzero,pdWeightProj_comp,ite_eq_right hlt.ne,map_zero,map_zero]

theorem on_grade {x : Pt A} (hx : x ∈ parSubgroup k k c) (i : ℤ)
    (D : D₀) (h : ∀ j < i, P c j D = 0) :
    P c i (Ad x D) = Ad (limitMapPoints c ⟨x,hx⟩) (P c i D) := by
  obtain ⟨S,hS⟩ := exists_finset_pdWeightProj_eq_zero c
  rw [← pdWeightProj_sum c hS D,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_or_ge j i with hji|hij
  · rw [h j hji,map_zero,map_zero,map_zero]
  exact graded_homogeneous c hx i j hij _ ⟨D,rfl⟩


end AlgebraicGeometry.GroupScheme

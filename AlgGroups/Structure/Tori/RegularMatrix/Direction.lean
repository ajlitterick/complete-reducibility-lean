import AlgGroups.Structure.SimpleFactors.Generation
import AlgGroups.Structure.Tori.RegularMatrix.TorusEntries

/-! # A torus-fixed direction separating all roots -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup Polynomial
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]
  {n : Type} [Fintype n] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
  (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hr : IsReductive k (Spec[k] A)) (ht : IsMaxTorusIdeal k A I)
  (f : CharLattice k I → k)
local notation "M" => ptMatrix m
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => (A ⧸ I)
local notation "V" => killSubgroup (k := k) I
local notation "Y" => direction m I ht f

section Root

variable {α : CharLattice k I} (hα : α ∈ rootSet I ht.isTorus)
  {c : k} (hc : ∀ x, f (x + α) = f x + c)
local notation "U" => rootPt I hr ht hα
local notation "R" => tangent m (rootDer I hr ht hα)
include hc

private theorem direction_times_root (s : k) :
    Y * M (U s) = M (U s) * Y + (c*s) • (R * M (U s)) := by
  have hz : Bialgebra.counitAlgHom k T (Additive.toMul α).val = 1 :=
    (Additive.toMul α).isGroupLikeElem_val.counit_eq_one
  ext i j
  have h := congrArg (functional I ht.isTorus f) (entry_relation m I ht hr hα s i j)
  simp only [map_sum,map_smul,smul_eq_mul,functional_eval _ _ _ hz c
    (functional_shift I ht.isTorus f α c hc),rootPoly_eval,rootPoly_derivative,
    entry_one,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  rw [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.mul_apply]
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h

theorem direction_conj_root (s : k) : act m (U s) Y = Y - (c*s) • R := by
  have h := congrArg (· * M (U s)⁻¹) (direction_times_root m I hr ht f hα hc s)
  simp only [add_mul,smul_mul_assoc,mul_assoc,ptMatrix_mul_inv,mul_one] at h
  rw [act_apply,mul_assoc]
  exact eq_sub_of_add_eq h.symm

theorem direction_root_der : Y * R - R * Y = c • R := by
  let p := rootPoly m I hr ht hα
  ext i j
  have he : (∑ l, C (Y i l) * p l j) - (∑ l, p i l * C (Y l j)) =
      X * (C c * ∑ l, C (R i l) * p l j) := by
    apply Polynomial.funext
    intro s
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_finsetSum,p,rootPoly_eval]
    rw [← Matrix.mul_apply,← Matrix.mul_apply,← Matrix.mul_apply,direction_times_root m I hr ht f hα hc,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_sub_cancel_left]
    ring
  have h := congrArg (fun q : Polynomial k => q.coeff 1) he
  change ((_ - _ : Polynomial k).coeff 1) = (X * _ : Polynomial k).coeff (0+1) at h
  rw [coeff_sub,coeff_X_mul,coeff_C_mul,coeff_zero_eq_eval_zero] at h
  simp only [finsetSum_coeff,coeff_C_mul,coeff_mul_C,p,rootPoly_coeff,eval_finsetSum,eval_mul,
    eval_C,rootPoly_eval,rootPt_zero,ptMatrix_one] at h
  rw [← Matrix.mul_apply,← Matrix.mul_apply,← Matrix.mul_apply,mul_one] at h
  exact h

end Root

include hr in
theorem direction_mem (c : rootSet I ht.isTorus → k)
    (hc : ∀ α x, f (x + α.val) = f x + c α) : Y ∈ fixed m V := by
  refine ⟨?_,direction_fixed m I ht f⟩
  intro g
  have hg : g ∈ Subgroup.closure ((V : Set Pt) ∪ rootPtSet I hr ht) := by
    rw [closure_killSubgroup_union_rootPtSet_eq_top]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨α,hα,s,rfl⟩
    · rw [direction_fixed m I ht f x hx,sub_self]
      exact Submodule.zero_mem _
    · rw [direction_conj_root m I hr ht f hα (hc ⟨α,hα⟩),sub_right_comm,sub_self,zero_sub]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨_,rfl⟩)
  | one =>
    rw [act_one,sub_self]
    exact Submodule.zero_mem _
  | mul a b _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨Ad a y + x,by rw [map_add,tangent_ad,hy,map_sub,hx,act_mul,sub_add_sub_cancel]⟩
  | inv a _ ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨-(Ad a⁻¹ x),by rw [map_neg,tangent_ad,hx,map_sub,← act_mul,inv_mul_cancel,
      act_one,neg_sub]⟩

end AlgebraicGeometry.GroupScheme.StableTorus

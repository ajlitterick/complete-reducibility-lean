import AlgGroups.Structure.SimpleFactors.Projection
import AlgGroups.Structure.Tori.RegularMatrix.Direction
import AlgGroups.Structure.Tori.RegularMatrix.Functions

/-! # A regular matrix has the torus as the identity component of its stabiliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {n : Type} [Fintype n] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
local notation "Mat" => Matrix n n k
local notation "Pt" => WithConv (A →ₐ[k] k)

def stabilizer (X : Mat) : Subgroup Pt where
  carrier := {g | act m g X = X}
  one_mem' := act_one m X
  mul_mem' {a b} ha hb := by
    change act m b X = X at hb
    change act m (a * b) X = X
    rw [act_mul,hb]
    exact ha
  inv_mem' {a} ha := by
    change act m a X = X at ha
    change act m a⁻¹ X = X
    exact ((congrArg (act m a⁻¹) ha).symm.trans (by rw [← act_mul,inv_mul_cancel,act_one]))

theorem tangent_stabilizer {X : Mat} {x : PointDerivation k A}
    (hx : x ∈ pointDerivationKill (k := k) (vanishingIdeal k A (stabilizer m X))) :
    X * tangent m x = tangent m x * X := by
  ext i j
  let a := ∑ l, X i l • m (glX k n l j)
  let b := ∑ l, X l j • m (glX k n i l)
  have h : a - b ∈ vanishingIdeal k A (stabilizer m X) := by
    intro g hg
    have he := (act_fixed m g X).mp hg
    have eq := congrArg (fun Y : Mat => Y i j) he.symm
    simp only [a,b,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero]
    simp only [Matrix.mul_apply,ptMatrix,Matrix.of_apply] at eq
    exact eq.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have he := hx _ h
  simp only [a,b,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] at he
  simp only [Matrix.mul_apply,tangent_apply]
  exact he.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
  (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hr : IsReductive k (Spec[k] A)) (ht : IsMaxTorusIdeal k A I)
local notation "V" => killSubgroup (k := k) I

def Regular (X : Mat) : Prop :=
  ∀ (α : CharLattice k I) (hα : α ∈ rootSet I ht.isTorus),
    X * tangent m (rootDer I hr ht hα) ≠ tangent m (rootDer I hr ht hα) * X

private theorem lie_stabilizer {X : Mat} (hX : Regular m I hr ht X)
    (J : Ideal A) [J.IsHopfIdeal k] (hj : J ≤ I)
    (hs : vanishingIdeal k A (stabilizer m X) ≤ J) :
    pointDerivationKill (k := k) J ≤ pointDerivationKill (k := k) I := by
  intro x hx
  obtain ⟨S,hS⟩ := exists_finset_torusWeightProj_eq_zero I ht.isTorus
  rw [← torusWeightProj_sum I ht.isTorus hS x]
  refine Submodule.sum_mem _ fun α _ => ?_
  have h := torusWeightProj_mem_pdWeightSpace I ht.isTorus α x
  by_cases hα : α = 0
  · subst α
    rw [pdWeightSpace_zero_of_isReductive I hr ht] at h
    exact h
  by_cases hb : pdWeightSpace I ht.isTorus α = ⊥
  · rw [hb,Submodule.mem_bot] at h
    rw [h]
    exact Submodule.zero_mem _
  have ha : α ∈ rootSet I ht.isTorus := ⟨hα,hb⟩
  have hd := torusWeightProj_mem_pointDerivationKill I ht.isTorus J hj hx α
  rw [pdWeightSpace_eq_span_rootDer I hr ht ha] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  rw [← hc] at hd ⊢
  by_cases hz : c = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hm : rootDer I hr ht ha ∈ pointDerivationKill (k := k) J := by
    simpa only [inv_smul_smul₀ hz] using Submodule.smul_mem _ c⁻¹ hd
  exact (hX α ha (tangent_stabilizer m (fun a h => hm a (hs h)))).elim

theorem stabilizer_index {X : Mat} (hx : X ∈ fixed m V) (hX : Regular m I hr ht X) :
    (V).relIndex (stabilizer m X) ≠ 0 := by
  let H := stabilizer m X
  let J := closureIdentityIdeal H
  have : IsDomain (A ⧸ J) := isDomain_closureIdentityIdeal H
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  have hj : J ≤ I := closureIdentityIdeal_le H I (fun a ha =>
    mem_of_forall_killsIdeal (k := k) I fun g hg => ha g
      (hx.2 _ ((mem_killSubgroup_iff _ _).mpr hg))) (killsIdeal_one _)
  have he : J = I := by
    by_contra hn
    have hne : I.map (Ideal.Quotient.mk J) ≠ ⊥ := by
      intro h
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h
      exact hn (le_antisymm hj h)
    obtain ⟨_,e,_⟩ := map_mk_hopfIdeal_properties (k := k) J I hj
    have : IsDomain ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := isDomain_of_bialgEquiv e
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) hne (Ideal.Quotient.nontrivial_iff.mp
      inferInstance)
    rw [algDim_eq_of_ringEquiv e.toAlgEquiv.toRingEquiv,
      ← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ J),
      ← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I),
      (pointDerivationQuotEquiv (k := k) J).finrank_eq,
      (pointDerivationQuotEquiv (k := k) I).finrank_eq] at hlt
    exact hlt.not_ge (Submodule.finrank_mono (lie_stabilizer m I hr ht hX J hj
      (vanishingIdeal_le_closureIdentityIdeal H)))
  have ht' : killSubgroup (k := k) J = V := by
    ext x
    rw [mem_killSubgroup_iff,mem_killSubgroup_iff,he]
  rw [← ht']
  exact mt (relIndex_eq_zero_of_le_right (le_killSubgroup_vanishingIdeal H))
    (relIndex_closureIdentity_ne_zero H)

end AlgebraicGeometry.GroupScheme.StableTorus

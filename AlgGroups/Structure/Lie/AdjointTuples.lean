import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.Kempf.KempfTheorem
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-!
# The adjoint action on tuples

The ambient group can be disconnected. Its identity component suffices
to compute the adjoint weights, since their Lie algebras agree.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.VectorOrbit

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "Lie" I:max => pointDerivationKill (k := k) I

/-- The diagonal adjoint action. -/
noncomputable def adjoint (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (I : Type) : Representation k (WithConv (A →ₐ[k] k)) (I → PointDerivation k A) where
  toFun g := (AdRep k A g).compLeft I
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

variable {I : Type}

lemma adjoint_apply (g : Pt A) (v : I → PointDerivation k A) (i : I) :
    adjoint k A I g v i = Ad g (v i) := rfl

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- The adjoint action is diagonal on the summands for the cocharacter. -/
private theorem Ad_component (c : Cocharacter k (Spec[k] A)) (x : PointDerivation k A)
    (n : ℤ) (t : kˣ) :
    Ad (cocharEval (k := k) c t) (pdWeightProj c n x) = (t : k) ^ n • pdWeightProj c n x := by
  let J := identityComponentIdeal k A
  have hc := cocharFactorsThrough_identityComponentIdeal' c
  let b := cocharRestrict J c hc
  obtain ⟨y,rfl⟩ := (bijective_subgroupLieMap_identityComponentIdeal k A).2 x
  have h : subgroupLieMap k J (pdWeightProj b n y) =
      pdWeightProj c n (subgroupLieMap k J y) := by
    ext a
    exact pdWeightProj_cocharRestrict J c hc n y a
  rw [← h,← kPointsPullHom_cocharEval_cocharRestrict J c hc t]
  have ha := subgroupLieMap_Ad J (cocharEval b t) (pdWeightProj b n y)
  rw [Ad_cocharEval_of_mem_dynWeightSpace b (show pdWeightProj b n y ∈ dynWeightSpace b n from
    ⟨y,rfl⟩) t,map_smul] at ha
  exact ha.symm

/-- Admissibility is exactly membership in the parabolic Lie algebra. -/
theorem weightGE_ad_iff (c : Cocharacter k (Spec[k] A)) (x : PointDerivation k A) :
    WeightGE (AdRep k A) c 0 x ↔ x ∈ Lie (dynamicParabolicIdeal k A c) := by
  rw [mem_pointDerivationKill_dynamicParabolic_iff]
  constructor
  · intro h n hn
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro f
    by_contra hf
    obtain ⟨q,hq⟩ := h (f.comp (pdWeightProj c n))
    refine hn.not_ge (le_of_forall_mul_zpow_eq hf (q := q) fun t => ?_)
    rw [← hq t,LinearMap.comp_apply,AdRep_apply,pdWeightProj_Ad (mem_leviSubgroup_cocharEval c t),
      Ad_component,map_smul,smul_eq_mul,mul_comm]
  · intro h f
    obtain ⟨S,hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
    refine ⟨∑ n ∈ S, Polynomial.C (f (pdWeightProj c n x)) * Polynomial.X ^ n.toNat,fun t => ?_⟩
    conv_lhs => rw [AdRep_apply,← pdWeightProj_sum c hS x,map_sum,map_sum]
    rw [Polynomial.eval_finsetSum,zpow_zero,one_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Ad_component,map_smul,smul_eq_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases hn : n < 0
    · rw [h n hn,map_zero,mul_zero,zero_mul]
    · rw [← zpow_natCast,Int.toNat_of_nonneg (le_of_not_gt hn),mul_comm]

/-- Being fixed by a cocharacter means membership in its Levi Lie algebra. -/
theorem fixed_ad_iff (c : Cocharacter k (Spec[k] A)) (x : PointDerivation k A) :
    (∀ t : kˣ, Ad (cocharEval (k := k) c t) x = x) ↔ x ∈ Lie (dynamicLeviIdeal k A c) := by
  constructor
  · intro h
    rw [mem_pointDerivationKill_dynamicLevi_iff]
    intro n hn
    obtain ⟨s,hs⟩ := exists_units_zpow_ne (k := k) hn
    rw [zpow_zero] at hs
    have he := pdWeightProj_Ad (mem_leviSubgroup_cocharEval c s) n x
    rw [h,Ad_component] at he
    have hz : ((s : k)^n - 1) • pdWeightProj c n x = 0 := by
      rw [sub_smul,one_smul,← he,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)
  · intro h t
    rw [pointDerivationKill_dynamicLevi_eq,mem_dynWeightSpace_iff] at h
    have he := Ad_component c x 0 t
    rwa [h,zpow_zero,one_smul] at he

variable [Finite I]

omit [IsAlgClosed k] [_root_.IsReduced A] in
/-- The tuple action is rational. -/
theorem rational_adjoint : IsRational (adjoint k A I) := by
  classical
  let : Fintype I := Fintype.ofFinite _
  intro f v
  choose a ha using fun i : I => isRationalRep_Ad (k := k) (A := A)
    (f.comp (LinearMap.single k (fun _ : I => PointDerivation k A) i)) (v i)
  refine ⟨∑ i, a i,fun g => ?_⟩
  rw [← Finset.univ_sum_single (adjoint k A I g v),map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => ha i g

theorem weightGE_adjoint_iff (c : Cocharacter k (Spec[k] A)) (v : I → PointDerivation k A) :
    WeightGE (adjoint k A I) c 0 v ↔ ∀ i, v i ∈ Lie (dynamicParabolicIdeal k A c) := by
  classical
  let : Fintype I := Fintype.ofFinite _
  simp only [← weightGE_ad_iff]
  constructor
  · exact fun h i f => h (f.comp (LinearMap.proj i))
  · intro h f
    choose q hq using fun i : I => h i
      (f.comp (LinearMap.single k (fun _ : I => PointDerivation k A) i))
    refine ⟨∑ i, q i,fun t => ?_⟩
    rw [← Finset.univ_sum_single (adjoint k A I _ v),map_sum,Polynomial.eval_finsetSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hq i t

omit [Finite I] in
theorem fixed_adjoint_iff (c : Cocharacter k (Spec[k] A)) (v : I → PointDerivation k A) :
    (∀ t : kˣ, adjoint k A I (cocharEval c t) v = v) ↔
      ∀ i, v i ∈ Lie (dynamicLeviIdeal k A c) := by
  simp only [← fixed_ad_iff]
  exact ⟨fun h i t => congrFun (h t) i,fun h t => funext fun i => h i t⟩

end AlgebraicGeometry.GroupScheme.VectorOrbit

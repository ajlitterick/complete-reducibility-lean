import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.GIT.TupleLimits
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Morphisms.AffinePoints

/-! # Pushing tuple limits along the quotient

We can lift a positive multiple of a quotient cocharacter.
On Laurent orbit functions this changes the variable by a positive
power, leaving the constant term, hence the limit, unchanged.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {c : Cocharacter k (Spec[k] A)}
  {d : Cocharacter k (Spec[k] B)} {n : ℕ}
local notation:max "Pt" Y:max => WithConv (Y →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem push_limit_points (f : B →ₐc[k] A) (h : IsCocharPow (cocharPush f c) d n)
    (hn : 0 < n) (x : Pt A) (hx : x ∈ parSubgroup k k c) (hy : pull f x ∈ parSubgroup k k d) :
    pull f (limitMapPoints c ⟨x,hx⟩) = limitMapPoints d ⟨pull f x,hy⟩ := by
  let φ : ℤ →+ ℤ := AddMonoidHom.mulLeft (n : ℤ)
  have hφ : Function.Injective φ := fun a b hab =>
    mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne') hab
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro b
  have key : (orbitHom k k c x).ofConv (f b) =
      AddMonoidAlgebra.mapDomainAlgHom k k φ ((orbitHom k k d (pull f x)).ofConv b) := by
    refine sub_eq_zero.mp (eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_)
    rw [map_sub, laurentEvalT_mapDomain, sub_eq_zero]
    have he : pull f (convPost k A (laurentEvalT k t) (orbitHom k k c x)) =
        convPost k B (laurentEvalT k (t ^ n)) (orbitHom k k d (pull f x)) := by
      rw [convPost_laurentEvalT_orbitHom,convPost_laurentEvalT_orbitHom,
        map_mul,map_mul,map_inv,← push_eval,h]
    have hz := AlgHom.congr_fun (congrArg WithConv.ofConv he) b
    change (convPost k A (laurentEvalT k t) (orbitHom k k c x)).ofConv (f b) = _ at hz
    rwa [convPost_ofConv_apply,convPost_ofConv_apply] at hz
  change (limitMapPoints c ⟨x,hx⟩).ofConv (f b) = _
  rw [limitMapPoints_ofConv_apply,limitMapPoints_ofConv_apply,← orbitHom_coeff,← orbitHom_coeff,key]
  have he := Finsupp.mapDomain_apply_of_injective hφ
    ((orbitHom k k d (pull f x)).ofConv b).coeff 0
  rw [map_zero] at he
  exact he

omit [IsAlgClosed k] in
theorem pull_par_iff (f : B →ₐc[k] A) (hs : Function.Surjective f)
    (x : Points (Spec[k] A) (baseSpec k)) :
    affinePoints f x ∈ dynamicParabolic k B (cocharPush f c) ↔ x ∈ dynamicParabolic k A c := by
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [affinePoints_apply,mem_dynamicParabolic_mapMulEquiv_iff,
    mem_dynamicParabolic_mapMulEquiv_iff,kPointsPullHom_mem_parSubgroup_cocharPush_iff f hs]

theorem push_par_pow (f : B →ₐc[k] A) (h : IsCocharPow (cocharPush f c) d n)
    (hn : 0 < n) (x : Points (Spec[k] A) (baseSpec k)) (hx : x ∈ dynamicParabolic k A c) :
    affinePoints f x ∈ dynamicParabolic k B d := by
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [affinePoints_apply,mem_dynamicParabolic_mapMulEquiv_iff,← h.mem_parSubgroup_iff hn]
  exact kPointsPullHom_mem_parSubgroup_cocharPush f c
    ((mem_dynamicParabolic_mapMulEquiv_iff k A c _).mp hx)

private theorem push_limit (f : B →ₐc[k] A) (h : IsCocharPow (cocharPush f c) d n)
    (hn : 0 < n) (x : Points (Spec[k] A) (baseSpec k)) (hx : x ∈ dynamicParabolic k A c) :
    limitMap k B d ⟨affinePoints f x,push_par_pow f h hn x hx⟩ =
      affinePoints f (limitMap k A c ⟨x,hx⟩) := by
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  have hy := (mem_dynamicParabolic_mapMulEquiv_iff k A c _).mp hx
  have hz := (h.mem_parSubgroup_iff hn _).mp (kPointsPullHom_mem_parSubgroup_cocharPush f c hy)
  have he := congrArg (Spec.mapMulEquiv (R := k) (S := B) (T := k))
    (push_limit_points f h hn y hy hz)
  rw [← affinePoints_apply,mapMulEquiv_limitMapPoints,mapMulEquiv_limitMapPoints] at he
  convert he.symm using 1
  congr 1
  exact Subtype.ext (affinePoints_apply f y)

variable {I : Type*} {v w : I → Points (Spec[k] A) (baseSpec k)}

theorem push_tuple_limit_pow (f : B →ₐc[k] A) (h : IsCocharPow (cocharPush f c) d n)
    (hn : 0 < n) (hl : HasTupleLimit c v w) :
    HasTupleLimit d (affinePoints f ∘ v) (affinePoints f ∘ w) := by
  obtain ⟨hv,rfl⟩ := hasTupleLimit_iff.mp hl
  exact hasTupleLimit_iff.mpr ⟨fun i => push_par_pow f h hn _ (hv i),
    funext fun i => push_limit f h hn _ (hv i)⟩

theorem push_tuple_limit (f : B →ₐc[k] A) (hl : HasTupleLimit c v w) :
    HasTupleLimit (cocharPush f c) (affinePoints f ∘ v) (affinePoints f ∘ w) :=
  push_tuple_limit_pow f (n := 1) (c := c) (fun t => by rw [pow_one]) Nat.one_pos hl

end AlgebraicGeometry.GroupScheme

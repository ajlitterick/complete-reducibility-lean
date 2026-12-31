import AlgGroups.Structure.SimpleFactors.Factors
import ReductiveReps.LowHeight.Pullback

/-!
# The simply connected cover of one component

The cover construction in `simplyConnectedCoversOfLeviComponents`
also yields a map whose image contains the simple factor. We retain
that property here for descent of semisimplicity.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
local notation "Φ" => rootSet I hT.isTorus

local notation:max "mkH" K:max => Bialgebra.Quotient.mkBialgHom (R := k) K
local notation:max "inc" K:max => kPointsPullHom (k := k) (mkH K)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem factor_le_derived_range (i : Φ) {c : Cocharacter k (Spec[k] A)}
    (hc : CocharFactorsThrough I c)
    (hi : ∀ j : Φ, cocharLatticeOf I c hc j.1 = 0 ↔
      j ∈ leviRootComponent (reductiveRootDatum I hr hT) 0 i) :
    let J := dynamicLeviIdeal k A c
    let K := derivedIdeal k (A ⧸ J)
    simpleFactorPoints I hr hT (rootCompOf I hr hT i.2) ≤
      ((inc J).comp (inc K)).range := by
  intro J K
  have : IsDomain (A ⧸ J) := (isReductive_dynamicLevi hr c).1
  have hJI : J ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  rw [simpleFactorPoints,Subgroup.closure_le]
  rintro _ ⟨α,hα,a,hC,rfl⟩
  obtain ⟨s,hs⟩ := exists_units_zpow_ne_one_of_ne_zero (k := k) (n := 1) one_ne_zero
  rw [zpow_one] at hs
  obtain ⟨t,ht,hts⟩ := exists_torusPtChar_eq I hT.isTorus hα.1 s
  let x := rootPt I hr hT hα (a / ((s : k) - 1))
  have he : t * x * t⁻¹ * x⁻¹ = rootPt I hr hT hα a := by
    have he' := torusPt_commutator_rootPt I hr hT hα t ht (a / ((s : k) - 1))
    rw [hts,mul_div_cancel₀ _ (sub_ne_zero.mpr hs)] at he'
    exact he'
  have hx : KillsIdeal k A J x := (killsIdeal_levi_iff k _).mpr
    (rootPt_mem_leviSubgroup_of_eq_zero I hr hT hα hc
      ((hi ⟨α,hα⟩).mpr (mem_leviRootComponent_zero_iff.mpr hC.symm)) _)
  obtain ⟨t',ht'⟩ := exists_kPointsPullHom_mk_eq J (fun _ h => ht _ (hJI h))
  obtain ⟨x',hx'⟩ := exists_kPointsPullHom_mk_eq J hx
  have hm : t' * x' * t'⁻¹ * x'⁻¹ ∈ derivedPoints k (A ⧸ J) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top t') (Subgroup.mem_top x')
  obtain ⟨z,hz⟩ := exists_kPointsPullHom_mk_eq K ((killsIdeal_derivedIdeal_iff _).mpr hm)
  exact ⟨z,by rw [MonoidHom.comp_apply,hz,map_mul,map_mul,map_mul,map_inv,map_inv,ht',hx',he]⟩

set_option maxHeartbeats 800000 in
theorem exists_factor_cover (i : Φ) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : IsDomain B) (hr' : IsReductive k (Spec[k] B)) (J : Ideal B)
      (_ : J.IsHopfIdeal k) (_ : IsDomain (B ⧸ J)) (hT' : IsMaxTorusIdeal k B J)
      (f : A →ₐc[k] B) (hle : I ≤ J.comap f),
      IsSimplyConnected J hr' hT' ∧
      (∃ t : SimpleDynkinType, t.IsCanonical ∧ IsOfDynkinType J hr' hT' t) ∧
      IsRootIso f I J hr hr' hT hT' hle (leviRootComponent (reductiveRootDatum I hr hT) 0 i) ∧
      simpleFactorPoints I hr hT (rootCompOf I hr hT i.2) ≤ (pull f).range := by
  obtain ⟨d,hd⟩ := exists_cochar_component (hred := hr) 0 i rfl
  obtain ⟨c,hc,rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus d
  let L := dynamicLeviIdeal k A c
  obtain ⟨hdL,hrL⟩ := isReductive_dynamicLevi hr c
  have hLI : L ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have : Algebra.FiniteType k (A ⧸ L) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hTL := hT.map_mk L hLI
  have := hTL.isHopfIdeal
  have := hTL.isDomain
  let K := derivedIdeal k (A ⧸ L)
  have : Algebra.FiniteType k ((A ⧸ L) ⧸ K) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hrK := isReductive_derivedSubgroup hrL
  obtain ⟨U,hU,hleU⟩ := exists_maxTorus_derived_le _ hTL
  have := hU.isHopfIdeal
  have := hU.isDomain
  have hss := isSemisimpleGroup_derived _ hrL hTL U hrK hU hleU
  obtain ⟨B,_,_,_,_,hr',J,_,_,hT',f,hle,h₁,h₂,hsc,h₃⟩ :=
    centralIsogenyFromSimplyConnected k _ hrK U hU hss
  obtain ⟨_,hL⟩ := isRootIso_levi I hr hT c hc L rfl hLI hrL hTL
  obtain ⟨_,hK⟩ := hL.trans (isRootIso_derived _ hrL hTL U hrK hU hleU)
  obtain ⟨hle',h⟩ := hK.trans (IsCentralStep.isRootIso (hle := hle) ⟨h₁,h₂,h₃⟩)
  have hs : {j : Φ | cocharLatticeOf I c hc j.1 = 0} =
      leviRootComponent (reductiveRootDatum I hr hT) 0 i := Set.ext hd
  rw [hs] at h
  have ht := exists_isOfDynkinType_of_subsingleton J hr' hT'
    ⟨_,h.1.mapsTo (Relation.EqvGen.refl i)⟩ h.subsingleton_component
  refine ⟨B,_,_,_,_,hr',J,_,_,hT',_,hle',hsc,ht,h,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := factor_le_derived_range i hc hd hx
  obtain ⟨z,rfl⟩ := kPointsPullHom_surjective_of_injective f h₂ y
  exact ⟨z,rfl⟩

end AlgebraicGeometry.GroupScheme.LowHeight

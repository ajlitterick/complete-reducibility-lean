/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.FoldedReductive
import ReductiveReps.HighestWeight.PAdic
import AlgGroups.Structure.Lie.SubgroupRootHomogeneous
import ReductiveReps.Isomorphism.CentralStep
import AlgGroups.Structure.RootDatum.LevelsIrreducible
import AlgGroups.Structure.Isogeny.Cocharacters

/-!
# Restriction of roots to a maximal torus of a closed subgroup

Let `H = Spec (A ⧸ J)` be a connected closed subgroup of the connected reductive group `G = Spec A`, with maximal tori `S ≤ T`.

* `charLatticeRes_surjective`: the restriction `X(T) → X(S)` is surjective.
* `exists_root_res_eq`: the roots of `H` are restrictions of roots of `G`.
* `cocharLatticeOf_eq_of_eval`: a cocharacter of `S` and its image in `T` have the same pairings with a character of `T`.
* `exists_maxTorus_of_regular`: if a regular cocharacter of `T` factors through `H` and `H` is reductive, then `T ∩ H` is a maximal torus of `H`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme


variable {k : Type u} [Field k] [IsAlgClosed k]

section Res

omit [IsAlgClosed k] in
private theorem addMonoidAlgebra_as_sum' {M : Type u} [AddCommGroup M] (w : AddMonoidAlgebra k M) :
    w = ∑ x ∈ w.coeff.support, AddMonoidAlgebra.single x (w.coeff x) := by
  classical
  ext y
  rw [AddMonoidAlgebra.coeff_sum, _root_.sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]

omit [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A'] [IsDomain A'] [IsDomain (A ⧸ I)] [IsDomain (A' ⧸ I')] in
/-- Restriction of characters to a subtorus is surjective. -/
theorem charLatticeRes_surjective {f : A →ₐc[k] A'} (hf : Function.Surjective f) (hle : I ≤ I'.comap f)
    (hT : IsTorus k (Spec[k] (A ⧸ I))) (hT' : IsTorus k (Spec[k] (A' ⧸ I'))) :
    Function.Surjective (charLatticeRes f I I' hle) := by
  classical
  let φ : (A ⧸ I) →ₐc[k] (A' ⧸ I') := quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp f)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
  have hφ_surj : Function.Surjective φ := fun z => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk I a, rfl⟩
  have hcomp : (torusCharEquiv I' hT').toAlgEquiv.toAlgHom.comp φ.toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom k k (charLatticeRes f I I' hle)).comp (torusCharEquiv I hT).toAlgEquiv.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change torusCharEquiv I' hT' (φ x.val) = AddMonoidAlgebra.mapDomainAlgHom k k (charLatticeRes f I I' hle) (torusCharEquiv I hT x.val)
    rw [← groupLikeMap_val φ x, torusCharEquiv_groupLike, torusCharEquiv_groupLike, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  intro y
  obtain ⟨u, hu⟩ := ((torusCharEquiv I' hT').surjective.comp hφ_surj) (AddMonoidAlgebra.single y (1 : k))
  change torusCharEquiv I' hT' (φ u) = AddMonoidAlgebra.single y (1 : k) at hu
  have h1 := AlgHom.congr_fun hcomp u
  change torusCharEquiv I' hT' (φ u) = AddMonoidAlgebra.mapDomainAlgHom k k (charLatticeRes f I I' hle) (torusCharEquiv I hT u) at h1
  rw [hu] at h1
  set w := torusCharEquiv I hT u
  rw [addMonoidAlgebra_as_sum' w, map_sum] at h1
  have hc := congrArg (fun f : AddMonoidAlgebra k (CharLattice k I') => f.coeff y) h1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_sum, _root_.sum_apply] at hc
  by_contra hnone
  push Not at hnone
  refine one_ne_zero (hc.trans (Finset.sum_eq_zero fun x _ => ?_))
  rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
  exact fun h => hnone x h.symm

omit [Algebra.FiniteType k A] [IsDomain (A ⧸ I)] in
/-- Two characters of a torus which agree at all points are equal. -/
theorem char_ext (hT : IsTorus k (Spec[k] (A ⧸ I))) {χ χ' : CharLattice k I}
    (h : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0), torusPtChar I t ht (Multiplicative.ofAdd χ) = torusPtChar I t ht (Multiplicative.ofAdd χ')) : χ = χ' := by
  by_contra hne
  obtain ⟨t, ht, h1⟩ := exists_torusPtChar_ne I hT hne
  exact h1 (h t ht)

omit [Algebra.FiniteType k A'] [IsDomain A'] [IsDomain (A' ⧸ I')] in
/-- Pairings of a cocharacter and of its image. -/
theorem cocharLatticeOf_eq_of_eval {f : A →ₐc[k] A'} (hle : I ≤ I'.comap f) {y : Cocharacter k (Spec[k] A)} (hy : CocharFactorsThrough I y)
    {τ : Cocharacter k (Spec[k] A')} (hτ : CocharFactorsThrough I' τ)
    (h : ∀ s, kPointsPullHom f (cocharEval (k := k) τ s) = cocharEval (k := k) y s) (χ : CharLattice k I) :
    cocharLatticeOf I' τ hτ (charLatticeRes f I I' hle χ) = cocharLatticeOf I y hy χ := by
  refine eq_of_forall_zpow_eq (k := k) fun s => ?_
  rw [← torusPtChar_cocharEval I' τ hτ, ← torusPtChar_cocharEval I y hy,
    torusPtChar_res hle _ (cocharEval_kills I' τ hτ s) (by rw [h]; exact cocharEval_kills I y hy s)]
  simp only [h]

end Res

section Sub

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {J : Ideal A} [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
  {I' : Ideal (A ⧸ J)} [I'.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ I')]

-- Keep the original domain hypotheses on A ⧸ J and its torus quotient.
/-- The roots of a closed subgroup are restrictions of roots. -/
theorem exists_root_res_eq {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    {I : Ideal A} [I.IsHopfIdeal k] {J : Ideal A} [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    {I' : Ideal (A ⧸ J)} [I'.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ I')]
    (hT : IsTorus k (Spec[k] (A ⧸ I))) (hT' : IsTorus k (Spec[k] ((A ⧸ J) ⧸ I')))
    (hle : I ≤ I'.comap (Bialgebra.Quotient.mkBialgHom (R := k) J)) {γ : CharLattice k I'} (hγ : γ ∈ rootSet I' hT') :
    ∃ δ ∈ rootSet I hT, charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) J) I I' hle δ = γ := by
  by_contra hne
  push Not at hne
  obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ.2
  have h1 := map_mem_iSup_pdWeightSpace (Bialgebra.Quotient.mkBialgHom (R := k) J) I I' hle hT hT' hγ.1 hD
  rw [iSup_eq_bot.2 fun δ => iSup_eq_bot.2 fun hδ => absurd hδ.2.1 (hne δ hδ.1), Submodule.mem_bot] at h1
  exact hD0 (subgroupLieMap_injective J (Eq.trans h1 (map_zero _).symm))

/-- **The maximal torus `T ∩ H` of a reductive subgroup `H` containing a regular cocharacter of `T`.** -/
theorem exists_maxTorus_of_regular (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (hredJ : IsReductive k (Spec[k] (A ⧸ J))) {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc)) (hcJ : CocharFactorsThrough J c) :
    ∃ (I' : Ideal (A ⧸ J)) (_ : I'.IsHopfIdeal k) (_ : IsDomain ((A ⧸ J) ⧸ I')), IsMaxTorusIdeal k (A ⧸ J) I' ∧
      ∀ h, KillsIdeal k (A ⧸ J) I' h ↔ KillsIdeal k A I (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) h) := by
  let c' := cocharRestrict J c hcJ
  have hev : ∀ s, kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) (cocharEval (k := k) c' s) = cocharEval (k := k) c s :=
    pointsPullHom_cocharEval_cocharRestrict J c hcJ
  obtain ⟨I', hT', hle'⟩ := exists_isMaxTorusIdeal_le_of_isTorusIdeal (isTorusIdeal_cocharImageIdeal c')
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  have hc' : CocharFactorsThrough I' c' := (cocharFactorsThrough_iff_le_cocharImageIdeal I' c').2 hle'
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg
  have h1 : ∀ h, KillsIdeal k (A ⧸ J) I' h → KillsIdeal k A I (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) h) := fun h hh => by
    rw [← hL, killsIdeal_dynamicLeviIdeal_iff_commute]
    intro s
    rw [← hev, ← map_mul, ← map_mul, mul_comm_of_killsIdeal_isTorus I' hT'.isTorus (cocharEval_kills I' c' hc' s) hh]
  have hle : I ≤ I'.comap (Bialgebra.Quotient.mkBialgHom (R := k) J) := fun a ha => mem_of_forall_killsIdeal (k := k) I' fun h hh => h1 h hh a ha
  have hreg' : IsRegularCochar I' hT'.isTorus (cocharLatticeOf I' c' hc') := fun γ hγ h0 => by
    obtain ⟨δ, hδ, rfl⟩ := exists_root_res_eq hT.isTorus hT'.isTorus hle hγ
    rw [cocharLatticeOf_eq_of_eval hle hc hc' hev] at h0
    exact hreg δ hδ h0
  have hL' := dynamicLeviIdeal_eq_of_isRegularCochar I' hredJ hT' c' hc' hreg'
  refine ⟨I', inferInstance, inferInstance, hT', fun h => ⟨h1 h, fun hh => ?_⟩⟩
  rw [← hL', killsIdeal_dynamicLeviIdeal_iff_commute]
  rw [← hL, killsIdeal_dynamicLeviIdeal_iff_commute] at hh
  exact fun s => kPointsPullHom_mk_injective J (by rw [map_mul, map_mul, hev, hh])

end Sub

end GroupScheme
end AlgebraicGeometry

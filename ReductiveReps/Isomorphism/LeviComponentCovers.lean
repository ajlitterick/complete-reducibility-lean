/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.SimplyConnectedCover
import AlgGroups.Structure.Radical.DerivedSemisimple
import AlgGroups.Structure.Levi.LeviRootDatum
import ReductiveReps.HighestWeight.LinkedLevi

/-!
# Simply connected covers of the components of Levi subgroups

Let `G = Spec A` be connected reductive with maximal torus `T`, and let `Φ₁` be an irreducible component of the roots `α` with `⟨α, c⟩ = 0`.

* `IsRootIso f I I' … S`: the homomorphism `Spec A' → Spec A` with comorphism `f` identifies the roots, coroots and root spaces of `Spec A'` with those of the
  roots in `S ⊆ Φ(G, T)`.
* `isRootIso_levi`, `isRootIso_derived`: the inclusions of a Levi subgroup and of the derived group.
* `exists_cochar_component`: `Φ₁` consists of all roots on which some cocharacter `d` vanishes.
* `simplyConnectedCoversOfLeviComponents`: **the simply connected cover of the derived group of `C_G(d)` is a simply connected simple group with roots `Φ₁`.**
-/

set_option linter.unusedSectionVars false

universe u

open CategoryTheory AlgebraicGeometry ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- If the roots of a connected reductive group form one component, the group has a canonical Dynkin type. -/
theorem exists_isOfDynkinType_of_subsingleton (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) (hne : (rootSet I hT.isTorus).Nonempty)
    (hsub : Subsingleton (GroupRootComponent I hred hT)) : ∃ t : SimpleDynkinType, t.IsCanonical ∧ IsOfDynkinType I hred hT t := by
  have := isReduced_reductiveRootDatum I hred hT
  have := finite_rootSet_subtype I hT
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨b⟩ : Nonempty (reductiveRootDatum I hred hT).Base := nonempty_base_of_rootDatum _
  obtain ⟨α, hα⟩ := hne
  let C := compOfRoot b ⟨α, hα⟩
  have hall : ∀ i : b.support, Quotient.mk (cartanSetoid b) i = C := fun i => by
    rw [← compOfRoot_of_mem_support]
    exact (rootComp_eq_iff_compOfRoot_eq b).1 (hsub.elim _ _)
  let f : compSupport b C ≃ b.support := Equiv.subtypeUnivEquiv hall
  refine ⟨compDynkinType b C, compDynkinType_isCanonical b C, b, (compEquiv b C).trans f, ?_⟩
  rw [← compCartan_submatrix_compEquiv b C]
  ext x y
  simp [compCartan, f]

section RootIso

variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']

/-- `f` identifies the roots, coroots and root spaces of `Spec A'` with those of the roots of `Spec A` in `S`. -/
def IsRootIso (f : A →ₐc[k] A') (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (I' : Ideal A') [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
    (hred : IsReductive k (Spec[k] A)) (hred' : IsReductive k (Spec[k] A'))
    (hT : IsMaxTorusIdeal k A I) (hT' : IsMaxTorusIdeal k A' I') (hle : I ≤ I'.comap f) (S : Set (rootSet I hT.isTorus)) : Prop :=
  Set.BijOn (fun i : rootSet I hT.isTorus => charLatticeRes f I I' hle i.1) S (rootSet I' hT'.isTorus) ∧
    ∀ i ∈ S, ∀ i' : rootSet I' hT'.isTorus, charLatticeRes f I I' hle i.1 = i'.1 →
      ((reductiveRootDatum I' hred' hT').coroot i').comp (charLatticeRes f I I' hle) = (reductiveRootDatum I hred hT).coroot i ∧
        Set.BijOn (PointDerivation.map f) (pdWeightSpace I' hT'.isTorus i'.1) (pdWeightSpace I hT.isTorus i.1)

variable {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred : IsReductive k (Spec[k] A)} {hred' : IsReductive k (Spec[k] A')}
  {hT : IsMaxTorusIdeal k A I} {hT' : IsMaxTorusIdeal k A' I'} {hle : I ≤ I'.comap f}

theorem charLatticeRes_trans_of_le {A₂ : Type u} [CommRing A₂] [HopfAlgebra k A₂] {g : A' →ₐc[k] A₂} {I₂ : Ideal A₂} [I₂.IsHopfIdeal k]
    (hle : I ≤ I'.comap f) (hle₂ : I' ≤ I₂.comap g) (hle₃ : I ≤ I₂.comap (g.comp f)) (χ : CharLattice k I) :
    charLatticeRes (g.comp f) I I₂ hle₃ χ = charLatticeRes g I' I₂ hle₂ (charLatticeRes f I I' hle χ) := by
  apply Additive.toMul.injective
  apply GroupLike.val_injective
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul χ).val
  change quotLiftBialgHom I _ _ (Additive.toMul χ).val = quotLiftBialgHom I' _ _ (quotLiftBialgHom I _ _ (Additive.toMul χ).val)
  rw [← ha]; rfl

theorem IsRootIso.trans {A₂ : Type u} [CommRing A₂] [HopfAlgebra k A₂] [Algebra.FiniteType k A₂] [IsDomain A₂] {g : A' →ₐc[k] A₂}
    {I₂ : Ideal A₂} [I₂.IsHopfIdeal k] [IsDomain (A₂ ⧸ I₂)] {hred₂ : IsReductive k (Spec[k] A₂)} {hT₂ : IsMaxTorusIdeal k A₂ I₂}
    {hle₂ : I' ≤ I₂.comap g} {S : Set (rootSet I hT.isTorus)} (h : IsRootIso f I I' hred hred' hT hT' hle S)
    (h' : IsRootIso g I' I₂ hred' hred₂ hT' hT₂ hle₂ Set.univ) : ∃ hle₃ : I ≤ I₂.comap (g.comp f), IsRootIso (g.comp f) I I₂ hred hred₂ hT hT₂ hle₃ S := by
  have hle₃ : I ≤ I₂.comap (g.comp f) := fun a ha => hle₂ (hle ha)
  have hres := charLatticeRes_trans_of_le hle hle₂ hle₃
  refine ⟨hle₃, ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun x hx => ?_⟩, fun i hiS i₂ hi => ?_⟩
  · change charLatticeRes (g.comp f) I I₂ hle₃ i.1 ∈ _
    rw [hres]
    exact h'.1.mapsTo (Set.mem_univ (⟨_, h.1.mapsTo hi⟩ : rootSet I' hT'.isTorus))
  · change charLatticeRes (g.comp f) I I₂ hle₃ i.1 = charLatticeRes (g.comp f) I I₂ hle₃ j.1 at hij
    rw [hres, hres] at hij
    exact h.1.injOn hi hj (congrArg Subtype.val (h'.1.injOn (Set.mem_univ (⟨_, h.1.mapsTo hi⟩ : rootSet I' hT'.isTorus)) (Set.mem_univ ⟨_, h.1.mapsTo hj⟩) hij))
  · obtain ⟨j, -, rfl⟩ := h'.1.surjOn hx
    obtain ⟨i, hi, hij⟩ := h.1.surjOn j.2
    refine ⟨i, hi, (hres _).trans ?_⟩
    exact congrArg _ hij
  · obtain ⟨h1, h2⟩ := h.2 i hiS ⟨_, h.1.mapsTo hiS⟩ rfl
    obtain ⟨h3, h4⟩ := h'.2 ⟨_, h.1.mapsTo hiS⟩ (Set.mem_univ _) i₂ ((hres _).symm.trans hi)
    refine ⟨AddMonoidHom.ext fun χ => ?_, (h2.comp h4).congr fun D _ => rfl⟩
    have h5 := DFunLike.congr_fun h3 (charLatticeRes f I I' hle χ)
    have h6 := DFunLike.congr_fun h1 χ
    change (reductiveRootDatum I₂ hred₂ hT₂).coroot i₂ (charLatticeRes (g.comp f) I I₂ hle₃ χ) = _
    rw [hres]
    exact h5.trans h6

theorem IsCentralStep.isRootIso (h : IsCentralStep f I I' hred hred' hT hT' hle) : IsRootIso f I I' hred hred' hT hT' hle Set.univ :=
  ⟨⟨fun i _ => h.2.2.1.mapsTo i.2, fun i _ j _ hij => Subtype.ext (h.2.2.1.injOn i.2 j.2 hij), fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h.2.2.1.surjOn hx
    exact ⟨⟨y, hy⟩, Set.mem_univ _, hxy⟩⟩, fun i _ => h.2.2.2 i⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem map_mk_injective (J : Ideal A) [J.IsHopfIdeal k] : Function.Injective (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J)) :=
  fun D₁ D₂ h => PointDerivation.ext fun z => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun F : PointDerivation k A => F a) h

/-- The weight spaces are determined by the action of the points of the torus. -/
theorem mem_pdWeightSpace_of_Ad (hT : IsTorus k (Spec[k] (A ⧸ I))) {E : PointDerivation k A} {χ : CharLattice k I}
    (h : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0), Ad t E = torusPtChar I t ht (Multiplicative.ofAdd χ) • E) : E ∈ pdWeightSpace I hT χ := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  have h1 : ∀ β, β ≠ χ → torusWeightProj I hT β E = 0 := fun β hβ => by
    by_contra hne
    refine hβ (torusVal_injective hT (MonoidHom.ext fun t => ?_))
    have h2 : torusWeightProj I hT β (Ad t.1 E) = torusPtChar I t.1 (kills_torusPts t) (Multiplicative.ofAdd β) • torusWeightProj I hT β E := by
      conv_lhs => rw [← torusWeightProj_sum I hT hS E]
      rw [map_sum, map_sum]
      have h3 : ∀ ν ∈ S, torusWeightProj I hT β (Ad t.1 (torusWeightProj I hT ν E)) =
          if β = ν then torusPtChar I t.1 (kills_torusPts t) (Multiplicative.ofAdd β) • torusWeightProj I hT β E else 0 := fun ν _ => by
        rw [Ad_of_mem_pdWeightSpace I hT t.1 (kills_torusPts t) (torusWeightProj_mem_pdWeightSpace I hT ν E), map_smul, torusWeightProj_comp]
        split_ifs with h4
        · rw [h4]
        · rw [smul_zero]
      rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq]
      split_ifs with h4
      · rfl
      · exact absurd (hS E β h4) hne
    rw [h t.1 (kills_torusPts t), map_smul] at h2
    exact (smul_left_injective k hne h2).symm
  rw [mem_pdWeightSpace_iff]
  conv_rhs => rw [← torusWeightProj_sum I hT hS E]
  by_cases hχ : χ ∈ S
  · rw [Finset.sum_eq_single_of_mem χ hχ fun β _ hβ => h1 β hβ]
  · rw [hS E χ hχ]
    exact (Finset.sum_eq_zero fun β hβ => h1 β fun h => hχ (h ▸ hβ)).symm

/-- An injective differential reflects weight spaces. -/
theorem mem_pdWeightSpace_of_map (hT : IsTorus k (Spec[k] (A ⧸ I))) (hT' : IsTorus k (Spec[k] (A' ⧸ I')))
    (hle : I ≤ I'.comap f) (hinj : Function.Injective (PointDerivation.map f)) {E : PointDerivation k A'} {α : CharLattice k I}
    (h : PointDerivation.map f E ∈ pdWeightSpace I hT α) : E ∈ pdWeightSpace I' hT' (charLatticeRes f I I' hle α) :=
  mem_pdWeightSpace_of_Ad hT' fun t ht => hinj (by
    have ht' : ∀ a ∈ I, (kPointsPullHom (k := k) f t).ofConv a = 0 := fun a ha => ht _ (hle ha)
    rw [PointDerivation.map_Ad, map_smul, torusPtChar_res hle t ht ht']
    exact Ad_of_mem_pdWeightSpace I hT _ ht' h)

/-- The inclusion of a closed subgroup which contains a root subgroup identifies the root spaces. -/
theorem bijOn_pdWeightSpace_mk (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] {I₁ : Ideal (A ⧸ J)} [I₁.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ I₁)]
    (hT : IsTorus k (Spec[k] (A ⧸ I))) (hT₁ : IsTorus k (Spec[k] ((A ⧸ J) ⧸ I₁)))
    (hle : I ≤ I₁.comap (Bialgebra.Quotient.mkBialgHom (R := k) J)) {α : CharLattice k I} (h1 : Module.finrank k (pdWeightSpace I hT α) = 1)
    (hne : pdWeightSpace I₁ hT₁ (charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) J) I I₁ hle α) ≠ ⊥)
    (hmaps : ∀ D ∈ pdWeightSpace I₁ hT₁ (charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) J) I I₁ hle α),
      PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J) D ∈ pdWeightSpace I hT α) :
    Set.BijOn (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J))
      (pdWeightSpace I₁ hT₁ (charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) J) I I₁ hle α)) (pdWeightSpace I hT α) := by
  have hinj := map_mk_injective (k := k) J
  refine ⟨hmaps, hinj.injOn, fun D hD => ?_⟩
  obtain ⟨D₁, hD₁, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨_, hmaps D₁ hD₁⟩ : pdWeightSpace I hT α)
    (fun h => h0 (hinj ((congrArg Subtype.val h).trans (map_zero _).symm)))).1 h1 ⟨D, hD⟩
  exact ⟨c • D₁, Submodule.smul_mem _ _ hD₁, (map_smul _ _ _).trans (congrArg Subtype.val hc)⟩

end RootIso

section Subgroups

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The inclusion of a Levi subgroup. -/
theorem isRootIso_levi (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c) (C : Ideal A) [C.IsHopfIdeal k] [IsDomain (A ⧸ C)]
    (hC : C = dynamicLeviIdeal k A c) (hCI : C ≤ I) [Algebra.FiniteType k (A ⧸ C)] (hredC : IsReductive k (Spec[k] (A ⧸ C)))
    [(I.map (Ideal.Quotient.mk C)).IsHopfIdeal k] [IsDomain ((A ⧸ C) ⧸ I.map (Ideal.Quotient.mk C))]
    (hIH : IsMaxTorusIdeal k (A ⧸ C) (I.map (Ideal.Quotient.mk C))) :
    ∃ hle : I ≤ (I.map (Ideal.Quotient.mk C)).comap (Bialgebra.Quotient.mkBialgHom (R := k) C),
      IsRootIso (Bialgebra.Quotient.mkBialgHom (R := k) C) I (I.map (Ideal.Quotient.mk C)) hred hredC hT hIH hle {i | cocharLatticeOf I c hc i.1 = 0} := by
  have hle : I ≤ (I.map (Ideal.Quotient.mk C)).comap (Bialgebra.Quotient.mkBialgHom (R := k) C) := fun a ha => Ideal.mem_map_of_mem _ ha
  let e := subquotCharEquiv (k := k) C I hCI
  have he : ∀ χ, e (charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) C) I (I.map (Ideal.Quotient.mk C)) hle χ) = χ := subquotCharEquiv_charLatticeRes (hT := hT) hCI hle
  have hroot := mem_rootSet_levi_iff I hT c hc C hC hCI hIH.isTorus
  have hmaps : ∀ i : rootSet I hT.isTorus, cocharLatticeOf I c hc i.1 = 0 →
      charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) C) I (I.map (Ideal.Quotient.mk C)) hle i.1 ∈ rootSet (I.map (Ideal.Quotient.mk C)) hIH.isTorus :=
    fun i hi => (hroot _).2 (by rw [he]; exact ⟨i.2, hi⟩)
  refine ⟨hle, ⟨hmaps, fun i _ j _ hij => Subtype.ext ?_, fun ν hν => ?_⟩, fun i hi i' hii' => ?_⟩
  · rw [← he i.1, ← he j.1]; exact congrArg e hij
  · obtain ⟨h1, h2⟩ := (hroot ν).1 hν
    exact ⟨⟨_, h1⟩, h2, e.injective (he _)⟩
  · obtain ⟨-, -, hcor⟩ := (subquotWeylIncl_properties (k := k) C I hCI hred hredC hT hIH).2.2.2.1 _ i'.2
    refine ⟨AddMonoidHom.ext fun χ => ?_, ?_⟩
    · have h1 : (weylRootDatum _ hredC hIH).coroot i'.1 (e.symm χ) = (weylRootDatum I hred hT).coroot (e i'.1) χ := DFunLike.congr_fun hcor χ
      have h2 : e i'.1 = i.1 := by rw [← hii']; exact he _
      rw [h2, show e.symm χ = charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) C) I (I.map (Ideal.Quotient.mk C)) hle χ from
        e.symm_apply_eq.2 (he χ).symm] at h1
      exact h1
    · rw [← hii']
      refine bijOn_pdWeightSpace_mk C hT.isTorus hIH.isTorus hle (finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT i.1 i.2) (hmaps i hi).2 fun D hD => ?_
      have h1 := (pdRestrict_mem_pdWeightSpace_iff C I hCI hT.isTorus hIH.isTorus _ D).1 hD
      rw [show subquotCharEquiv (k := k) C I hCI _ = i.1 from he _] at h1
      exact h1

/-- The inclusion of the derived group. -/
theorem isRootIso_derived [Algebra.FiniteType k (A ⧸ derivedIdeal k A)] (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k]
    [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')] (hred' : IsReductive k (Spec[k] (A ⧸ derivedIdeal k A)))
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I') (hle : I ≤ I'.comap (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A))) :
    IsRootIso (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A)) I I' hred hred' hT hT' hle Set.univ := by
  have hbij : Set.BijOn (charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A)) I I' hle) (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) :=
    derivedCharRes_bijOn_rootSet I hred hT I' hT' hle
  refine ⟨⟨fun i _ => hbij.mapsTo i.2, fun i _ j _ hij => Subtype.ext (hbij.injOn i.2 j.2 hij), fun x hx => ?_⟩, fun i _ i' hii' => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := hbij.surjOn hx
    exact ⟨⟨y, hy⟩, Set.mem_univ _, hxy⟩
  · refine AddMonoidHom.ext fun χ => ?_
    have h1 := derivedCharRes_coroot_eq I hred hT I' hT' hle i.2 χ
    change (weylRootDatum I' hred' hT').coroot i'.1 (derivedCharRes I I' hle χ) = _
    rw [← hii']
    exact h1
  · rw [← hii']
    refine bijOn_pdWeightSpace_mk _ hT.isTorus hT'.isTorus hle (finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT i.1 i.2) (hbij.mapsTo i.2).2 fun D hD => ?_
    have h1 := rootDer_mem_pdWeightSpace I hred hT i.2
    let D₁ : PointDerivation k (A ⧸ derivedIdeal k A) := (pointDerivationQuotEquiv (k := k) (derivedIdeal k A)).symm
      ⟨_, pdWeightSpace_le_pointDerivationKill_derivedIdeal I hT.isTorus i.2 h1⟩
    have h2 : PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A)) D₁ = rootDer I hred hT i.2 :=
      congrArg Subtype.val ((pointDerivationQuotEquiv (k := k) (derivedIdeal k A)).apply_symm_apply _)
    have h3 : D₁ ∈ pdWeightSpace I' hT'.isTorus (charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A)) I I' hle i.1) :=
      mem_pdWeightSpace_of_map hT.isTorus hT'.isTorus hle (map_mk_injective _) (by rw [h2]; exact h1)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨D₁, h3⟩ : pdWeightSpace I' hT'.isTorus _)
      (fun h => rootDer_ne_zero I hred hT i.2 (by rw [← h2, show D₁ = 0 from congrArg Subtype.val h, map_zero]))).1
        (finrank_pdWeightSpace_eq_one_of_mem_rootSet I' hred' hT' _ (hbij.mapsTo i.2)) ⟨D, hD⟩
    have h4 : c • D₁ = D := congrArg Subtype.val hc
    rw [← h4, map_smul, h2]
    exact Submodule.smul_mem _ _ h1

variable {I hred hT}

/-- An irreducible component of the roots of a Levi subgroup consists of the roots on which some cocharacter vanishes. -/
theorem exists_cochar_component (c : CocharLattice k I) (i₀ : rootSet I hT.isTorus) (h0 : c i₀.1 = 0) :
    ∃ d : CocharLattice k I, ∀ i, d i.1 = 0 ↔ i ∈ leviRootComponent (reductiveRootDatum I hred hT) c i₀ := by
  classical
  have := finite_rootSet_subtype I hT
  have := moduleFinite_charLattice I hT.isTorus
  let S := leviRootComponent (reductiveRootDatum I hred hT) c i₀
  have hc : ∀ i ∈ S, c i.1 = 0 := fun i hi => by
    have key : ∀ a b, Relation.EqvGen (leviRootRel (reductiveRootDatum I hred hT) c) a b → (c a.1 = 0 ↔ c b.1 = 0) := fun a b h => by
      induction h with
      | rel x y hxy => exact ⟨fun _ => hxy.2.1, fun _ => hxy.1⟩
      | refl => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key _ _ hi).1 h0
  let N := Submodule.span ℤ (Subtype.val '' S)
  have h1 : ∀ j ∉ S, ∃ y : CocharLattice k I, (∀ i ∈ S, y i.1 = 0) ∧ y j.1 ≠ 0 := fun j hj => by
    obtain ⟨y, hy1, hy2⟩ := exists_addMonoidHom_apply_ne_zero_of_forall_smul_not_mem N j.1 fun n hn hmem => by
      have hcN : ∀ x ∈ N, c x = 0 := fun x hx => by
        induction hx using Submodule.span_induction with
        | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact hc i hi
        | zero => exact map_zero _
        | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
        | smul a x _ hx => rw [map_zsmul, hx, smul_zero]
      have hcj : c j.1 = 0 := by
        have h2 := hcN _ hmem
        rw [map_zsmul] at h2
        exact (smul_eq_zero.1 h2).resolve_left hn
      have horth : ∀ i ∈ S, (reductiveRootDatum I hred hT).coroot j i.1 = 0 := fun i hi => by
        by_contra hne
        exact hj (Relation.EqvGen.trans _ _ _ hi (Relation.EqvGen.rel _ _ ⟨hc i hi, hcj, hne⟩))
      have h3 : ∀ x ∈ N, (reductiveRootDatum I hred hT).coroot j x = 0 := fun x hx => by
        induction hx using Submodule.span_induction with
        | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact horth i hi
        | zero => exact map_zero _
        | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
        | smul a x _ hx => rw [map_zsmul, hx, smul_zero]
      have h4 := h3 _ hmem
      rw [map_zsmul, show (reductiveRootDatum I hred hT).coroot j j.1 = 2 from (weylRootDatum_s_smul I hred hT j.2).1, smul_eq_mul] at h4
      omega
    exact ⟨y, fun i hi => hy1 _ (Submodule.subset_span ⟨i, hi, rfl⟩), hy2⟩
  have h2 : ∀ F : Finset (rootSet I hT.isTorus), (∀ j ∈ F, j ∉ S) → ∃ y : CocharLattice k I, (∀ i ∈ S, y i.1 = 0) ∧ ∀ j ∈ F, y j.1 ≠ 0 := fun F => by
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨0, fun _ _ => rfl, by simp⟩
    | insert j F hjF ih =>
      intro hF
      obtain ⟨y, hy1, hy2⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      obtain ⟨z, hz1, hz2⟩ := h1 j (hF j (Finset.mem_insert_self _ _))
      have hfin : (⋃ i ∈ insert j F, {m : ℤ | m * y i.1 + z i.1 = 0}).Finite := by
        refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => Set.Subsingleton.finite fun m hm m' hm' => ?_
        have hm : m * y i.1 + z i.1 = 0 := hm
        have hm' : m' * y i.1 + z i.1 = 0 := hm'
        have hyi : y i.1 ≠ 0 := fun h => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [h, mul_zero, zero_add] at hm; exact hz2 hm
          · exact hy2 i hi h
        exact mul_right_cancel₀ hyi (by omega)
      obtain ⟨m, hm⟩ := hfin.exists_notMem
      refine ⟨m • y + z, fun i hi => ?_, fun i hi h => hm (Set.mem_biUnion hi ?_)⟩
      · change m • y i.1 + z i.1 = 0
        rw [hy1 i hi, hz1 i hi, smul_zero, add_zero]
      · exact h
  obtain ⟨y, hy1, hy2⟩ := h2 (Set.toFinite Sᶜ).toFinset fun j hj => (Set.Finite.mem_toFinset _).1 hj
  exact ⟨y, fun i => ⟨fun h => by_contra fun hi => hy2 i ((Set.Finite.mem_toFinset _).2 hi) h, hy1 i⟩⟩

end Subgroups

/-- If the roots of `Spec A'` are identified with an irreducible component, then they form one component. -/
theorem IsRootIso.subsingleton_component {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
    {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
    {hred : IsReductive k (Spec[k] A)} {hred' : IsReductive k (Spec[k] A')}
    {hT : IsMaxTorusIdeal k A I} {hT' : IsMaxTorusIdeal k A' I'} {hle : I ≤ I'.comap f} {c : CocharLattice k I} {i₀ : rootSet I hT.isTorus}
    (h : IsRootIso f I I' hred hred' hT hT' hle (leviRootComponent (reductiveRootDatum I hred hT) c i₀)) : Subsingleton (GroupRootComponent I' hred' hT') := by
  have key : ∀ a a₁, Relation.EqvGen (leviRootRel (reductiveRootDatum I hred hT) c) a a₁ → a ∈ leviRootComponent (reductiveRootDatum I hred hT) c i₀ →
      ∀ j j₁ : rootSet I' hT'.isTorus, charLatticeRes f I I' hle a.1 = j.1 → charLatticeRes f I I' hle a₁.1 = j₁.1 →
        rootComp (reductiveRootDatum I' hred' hT') j = rootComp (reductiveRootDatum I' hred' hT') j₁ := fun a a₁ hr => by
    induction hr with
    | rel x y hxy =>
      intro hx j j₁ hj hj₁
      have hy := Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ hxy)
      refine rootComp_eq_iff.2 (Relation.EqvGen.rel _ _ ?_)
      have h1 := DFunLike.congr_fun (h.2 y hy j₁ hj₁).1 x.1
      have h2 : (reductiveRootDatum I' hred' hT').coroot j₁ (charLatticeRes f I I' hle x.1) = (reductiveRootDatum I hred hT).coroot y x.1 := h1
      rw [hj] at h2
      change (reductiveRootDatum I' hred' hT').coroot j₁ j.1 ≠ 0
      rw [h2]
      exact hxy.2.2
    | refl x => intro _ j j₁ hj hj₁; rw [Subtype.ext (hj.symm.trans hj₁)]
    | symm x y hxy ih => intro hy j j₁ hj hj₁; exact (ih (Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ hxy)) j₁ j hj₁ hj).symm
    | trans x y z hxy _ ih1 ih2 =>
      intro hx j j₁ hj hj₁
      have hy := Relation.EqvGen.trans _ _ _ hx hxy
      exact (ih1 hx j ⟨_, h.1.mapsTo hy⟩ hj rfl).trans (ih2 hy _ j₁ rfl hj₁)
  refine ⟨fun C C₁ => ?_⟩
  induction C using Quotient.inductionOn with
  | h j =>
    induction C₁ using Quotient.inductionOn with
    | h j₁ =>
      obtain ⟨a, ha, haj⟩ := h.1.surjOn j.2
      obtain ⟨a₁, ha₁, haj₁⟩ := h.1.surjOn j₁.2
      exact key a a₁ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha) ha₁) ha j j₁ haj haj₁

/-- **Every component of a Levi subgroup has a simply connected cover.** -/
theorem simplyConnectedCoversOfLeviComponents : SimplyConnectedCoversOfLeviComponents k A := by
  intro hred I _ _ hT c₀ i₀ h0
  obtain ⟨d, hd⟩ := exists_cochar_component (hred := hred) c₀ i₀ h0
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus d
  obtain ⟨hdomC, hredC⟩ := isReductive_dynamicLevi hred c
  have hCI : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hIH : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c) (I.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c))) := hT.map_mk _ hCI
  have := hIH.isHopfIdeal
  have := hIH.isDomain
  have : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hredB := isReductive_derivedSubgroup hredC
  obtain ⟨I₁, hT₁, hle₁⟩ := exists_maxTorus_derived_le _ hIH
  have := hT₁.isHopfIdeal
  have := hT₁.isDomain
  have hss := isSemisimpleGroup_derived _ hredC hIH I₁ hredB hT₁ hle₁
  obtain ⟨A', i1, i2, i3, i4, hred', I', i5, i6, hT', f, hle, h1, h2, hsc, h3⟩ := centralIsogenyFromSimplyConnected k _ hredB I₁ hT₁ hss
  obtain ⟨hle₀, hL⟩ := isRootIso_levi I hred hT c hc _ rfl hCI hredC hIH
  obtain ⟨hle₂, hLD⟩ := hL.trans (isRootIso_derived _ hredC hIH I₁ hredB hT₁ hle₁)
  obtain ⟨hle₃, h⟩ := hLD.trans (IsCentralStep.isRootIso (hle := hle) ⟨h1, h2, h3⟩)
  have hS : {i : rootSet I hT.isTorus | cocharLatticeOf I c hc i.1 = 0} = leviRootComponent (reductiveRootDatum I hred hT) c₀ i₀ := Set.ext hd
  rw [hS] at h
  have hsub := h.subsingleton_component
  obtain ⟨t, ht, ht'⟩ := exists_isOfDynkinType_of_subsingleton I' hred' hT' ⟨_, h.1.mapsTo (Relation.EqvGen.refl i₀)⟩ hsub
  refine ⟨A', i1, i2, i3, i4, hred', I', i5, i6, hT', _, hle₃, hsc, ⟨t, ht, ht'⟩, ?_, h.2⟩
  have hr : Set.range (reductiveRootDatum I' hred' hT').root = rootSet I' hT'.isTorus := Subtype.range_coe
  rw [hr]
  exact h.1

end GroupScheme
end AlgebraicGeometry

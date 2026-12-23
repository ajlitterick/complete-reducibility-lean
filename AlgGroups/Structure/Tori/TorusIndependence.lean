/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.RootDatumOfModel

/-!
# Independence of the maximal torus: transport of the root set along conjugation

If `σ : A ≃ₐc[k] A` is a Hopf automorphism (e.g. conjugation `conjBialgEquiv g`) and `I, I'` are
torus ideals with `I' = σ⁻¹ I`, then `σ` induces an isomorphism `ψ : X(T') ≃ X(T)` carrying the
root set of `T'` onto that of `T` (`charLatticeEquivOfComap_image_rootSet`).  Combined with conjugacy of
maximal tori (`maximalTori_conjugate`) and the model theorems of `RootDatumOfModel`, this shows
that the Dynkin type and simple connectedness (for the classical models) do not depend on the
maximal torus.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option linter.unusedSectionVars false

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

section Transport

variable (σ : A ≃ₐc[k] A) (I I' : Ideal A) [I.IsHopfIdeal k] [I'.IsHopfIdeal k]
  (hII' : ∀ a, a ∈ I' ↔ σ a ∈ I)

include hII' in
/-- The induced bialgebra isomorphism `A ⧸ I' ≃ A ⧸ I`. -/
noncomputable def quotBialgEquivOfComap : (A ⧸ I') ≃ₐc[k] (A ⧸ I) :=
  let f : (A ⧸ I') →ₐc[k] (A ⧸ I) :=
    quotLiftBialgHom I' ((Bialgebra.Quotient.mkBialgHom (R := k) I).comp σ.toBialgHom)
      (fun a ha => by
        change Ideal.Quotient.mk I (σ a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]; exact (hII' a).1 ha)
  BialgEquiv.ofBijective f (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk I (σ a) = 0 at hz
      rw [Ideal.Quotient.eq_zero_iff_mem] at hz
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact (hII' a).2 hz
    · intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, rfl⟩ := σ.surjective b
      exact ⟨Ideal.Quotient.mk I' a, rfl⟩)

include hII' in
lemma quotBialgEquivOfComap_mk (a : A) :
    quotBialgEquivOfComap σ I I' hII' (Ideal.Quotient.mk I' a) = Ideal.Quotient.mk I (σ a) := rfl

/-- The isomorphism of group-like elements induced by `quotBialgEquivOfComap`. -/
noncomputable def groupLikeEquivOfComap : GroupLike k (A ⧸ I') ≃* GroupLike k (A ⧸ I) :=
  MulEquiv.ofBijective (groupLikeMap (quotBialgEquivOfComap σ I I' hII').toBialgHom) (by
    constructor
    · intro x y h
      apply GroupLike.val_injective
      exact (quotBialgEquivOfComap σ I I' hII').injective (congrArg GroupLike.val h)
    · intro y
      refine ⟨⟨(quotBialgEquivOfComap σ I I' hII').symm y.val,
        y.isGroupLikeElem_val.map (quotBialgEquivOfComap σ I I' hII').symm.toBialgHom⟩, ?_⟩
      apply GroupLike.val_injective
      exact (quotBialgEquivOfComap σ I I' hII').apply_symm_apply y.val)

/-- The induced isomorphism `X(T') ≃ X(T)` of character lattices. -/
noncomputable def charLatticeEquivOfComap : CharLattice k I' ≃+ CharLattice k I :=
  (groupLikeEquivOfComap σ I I' hII').toAdditive

lemma charLatticeEquivOfComap_val (x : CharLattice k I') :
    (Additive.toMul (charLatticeEquivOfComap σ I I' hII' x)).val =
      quotBialgEquivOfComap σ I I' hII' (Additive.toMul x).val := rfl

variable (hT : IsTorus k (Spec[k] (A ⧸ I)))
  (hT' : IsTorus k (Spec[k] (A ⧸ I')))

/-- `torusChar` is equivariant for `σ` and `ψ`. -/
lemma torusChar_comp_eq_mapDomain (a : A) :
    torusChar I hT (σ a) = AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I') k k
      (charLatticeEquivOfComap σ I I' hII').toAddMonoidHom
      (torusChar I' hT' a) := by
  have key : ((torusCharEquiv I hT).toBialgHom.toAlgHom).comp
        (quotBialgEquivOfComap σ I I' hII').toBialgHom.toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I') k k
        (charLatticeEquivOfComap σ I I' hII').toAddMonoidHom).comp
        (torusCharEquiv I' hT').toBialgHom.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I') (torusCharEquiv I' hT')
    intro x
    change torusCharEquiv I hT ((groupLikeEquivOfComap σ I I' hII' x).val) =
      AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I') k k
        (charLatticeEquivOfComap σ I I' hII').toAddMonoidHom
        (torusCharEquiv I' hT' x.val)
    rw [torusCharEquiv_groupLike, torusCharEquiv_groupLike,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  exact AlgHom.congr_fun key (Ideal.Quotient.mk I' a)

omit [IsAlgClosed k] in
open Classical in
/-- Weight coefficients are unchanged when the weight lattice is mapped injectively. -/
lemma diagConjCoeff_mapDomain_of_injective {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (f : M →+ N) (hf : Function.Injective f)
    (φ' : A →ₐc[k] AddMonoidAlgebra k N)
    (h : ∀ a, φ' a = AddMonoidAlgebra.mapDomainAlgHom k k f (φ a)) (m : M) (a : A) :
    diagConjCoeff φ' (f m) a = diagConjCoeff φ m a := by
  have h1 := congrArg (fun F => (WithConv.ofConv F a).coeff (f m))
    (diagOrbitHom_mapDomain A φ f φ' h (WithConv.toConv (AlgHom.id k A)))
  simp only [diagOrbitHom_coeff] at h1
  rw [convPost_ofConv_apply] at h1
  change diagConjCoeff φ' (f m) a = (AddMonoidAlgebra.mapDomainAlgHom k A f
    ((diagOrbitHom A φ (WithConv.toConv (AlgHom.id k A))).ofConv a)).coeff (f m) at h1
  rw [h1, AddMonoidAlgebra.mapDomainAlgHom_apply]
  exact (Finsupp.mapDomain_apply_of_injective hf _ m).trans (diagOrbitHom_coeff A φ (WithConv.toConv (AlgHom.id k A)) a m)

/-- The underlying algebra map of a bialgebra automorphism. -/
def bialgEquivAlgHom (σ : A ≃ₐc[k] A) : A →ₐ[k] A := σ.toBialgHom.toAlgHom

omit [IsAlgClosed k] in
lemma bialgEquivAlgHom_apply (σ : A ≃ₐc[k] A) (a : A) : bialgEquivAlgHom σ a = σ a := rfl

omit [IsAlgClosed k] in
lemma counit_bialgEquivAlgHom (σ : A ≃ₐc[k] A) (a : A) :
    Coalgebra.counit (R := k) (bialgEquivAlgHom σ a) = Coalgebra.counit (R := k) a :=
  CoalgHomClass.counit_comp_apply σ a

omit [IsAlgClosed k] in
lemma counit_bialgEquivAlgHom_symm (σ : A ≃ₐc[k] A) (a : A) :
    Coalgebra.counit (R := k) (bialgEquivAlgHom σ.symm a) = Coalgebra.counit (R := k) a := by
  have := counit_bialgEquivAlgHom σ (σ.symm a)
  rw [bialgEquivAlgHom_apply, BialgEquiv.apply_symm_apply] at this
  exact this.symm

omit [IsAlgClosed k] in
lemma pdComp_apply_symm (σ : A ≃ₐc[k] A) (D : PointDerivation k A) (a : A) :
    pdComp D (bialgEquivAlgHom σ) (counit_bialgEquivAlgHom σ) (σ.symm a) = D a := by
  rw [pdComp_apply]; exact congrArg D (BialgEquiv.apply_symm_apply σ a)

omit [IsAlgClosed k] in
lemma pdComp_symm_apply (σ : A ≃ₐc[k] A) (D : PointDerivation k A) (a : A) :
    pdComp D (bialgEquivAlgHom σ.symm) (counit_bialgEquivAlgHom_symm σ) (σ a) = D a := by
  rw [pdComp_apply]; exact congrArg D (BialgEquiv.symm_apply_apply σ a)

set_option maxHeartbeats 1000000 in
-- The proof is long and does not elaborate within the default limit.
/-- Weight projections are intertwined by `σ`. -/
lemma torusWeightProj_pdComp (α : CharLattice k I') (D : PointDerivation k A) :
    torusWeightProj I' hT' α (pdComp D (bialgEquivAlgHom σ) (counit_bialgEquivAlgHom σ)) =
      pdComp (torusWeightProj I hT (charLatticeEquivOfComap σ I I' hII' α) D)
        (bialgEquivAlgHom σ) (counit_bialgEquivAlgHom σ) := by
  refine PointDerivation.ext fun a => ?_
  have h2 := map_diagConjCoeff_comp (M := CharLattice k I) σ.toBialgHom (torusChar I hT)
    (charLatticeEquivOfComap σ I I' hII' α) a
  have h3 := diagConjCoeff_mapDomain_of_injective (M := CharLattice k I') (N := CharLattice k I) (torusChar I' hT')
    (charLatticeEquivOfComap σ I I' hII').toAddMonoidHom
    (charLatticeEquivOfComap σ I I' hII').injective
    ((torusChar I hT).comp σ.toBialgHom) (fun b => torusChar_comp_eq_mapDomain σ I I' hII' hT hT' b) α a
  have h4 : σ (diagConjCoeff (M := CharLattice k I') (torusChar I' hT') α a) =
      diagConjCoeff (M := CharLattice k I) (torusChar I hT)
        (charLatticeEquivOfComap σ I I' hII' α) (σ a) := by
    rw [← h3]; exact h2
  rw [torusWeightProj_apply, pdComp_apply, pdComp_apply, torusWeightProj_apply]
  exact congrArg D h4

/-- Roots correspond under `charLatticeEquivOfComap`. -/
lemma mem_rootSet_iff_equiv (α : CharLattice k I') :
    charLatticeEquivOfComap σ I I' hII' α ∈ rootSet I hT ↔ α ∈ rootSet I' hT' := by
  set ψ := charLatticeEquivOfComap σ I I' hII' with hψ
  have h0 : ψ α ≠ 0 ↔ α ≠ 0 := by
    rw [ne_eq, ne_eq, map_eq_zero_iff _ ψ.injective]
  rw [mem_rootSet_iff, mem_rootSet_iff, h0]
  refine and_congr_right fun _ => ?_
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨D, hD, hD0⟩
    refine ⟨pdComp D (bialgEquivAlgHom σ) (counit_bialgEquivAlgHom σ), ?_, ?_⟩
    · rw [mem_pdWeightSpace_iff] at hD ⊢
      rw [torusWeightProj_pdComp σ I I' hII' hT hT', hD]
    · intro h
      apply hD0
      refine PointDerivation.ext fun a => ?_
      rw [← pdComp_apply_symm σ D a, h]; rfl
  · rintro ⟨D', hD', hD'0⟩
    set E := pdComp D' (bialgEquivAlgHom σ.symm) (counit_bialgEquivAlgHom_symm σ) with hE
    have key : pdComp E (bialgEquivAlgHom σ) (counit_bialgEquivAlgHom σ) = D' := by
      refine PointDerivation.ext fun a => ?_
      rw [pdComp_apply, hE, pdComp_apply]
      exact congrArg D' (BialgEquiv.symm_apply_apply σ a)
    refine ⟨E, ?_, ?_⟩
    · rw [mem_pdWeightSpace_iff] at hD' ⊢
      have h := torusWeightProj_pdComp σ I I' hII' hT hT' α E
      rw [key, hD'] at h
      refine PointDerivation.ext fun a => ?_
      have := congrArg (fun F : PointDerivation k A => F (σ.symm a)) h
      simp only [pdComp_apply_symm] at this
      rw [← this, ← key, pdComp_apply_symm]
    · intro h
      apply hD'0
      rw [← key, h]; refine PointDerivation.ext fun a => ?_; rfl

/-- **The root set is transported by conjugation.** -/
theorem charLatticeEquivOfComap_image_rootSet :
    charLatticeEquivOfComap σ I I' hII' '' rootSet I' hT' = rootSet I hT := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_rootSet_iff_equiv σ I I' hII' hT hT' x).2 hx
  · intro hy
    refine ⟨(charLatticeEquivOfComap σ I I' hII').symm y, ?_, by simp⟩
    rw [← mem_rootSet_iff_equiv σ I I' hII' hT hT']
    simpa using hy

end Transport

section Conjugacy

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **Any two maximal tori have isomorphic character lattices carrying root set to root set**
(via conjugacy of maximal tori). -/
theorem exists_charLatticeEquiv_image_rootSet {I I' : Ideal A} [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] [I'.IsHopfIdeal k] [IsDomain (A ⧸ I')] (hT : IsMaxTorusIdeal k A I)
    (hT' : IsMaxTorusIdeal k A I') :
    ∃ ψ : CharLattice k I' ≃+ CharLattice k I,
      ψ '' rootSet I' hT'.isTorus = rootSet I hT.isTorus := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ := hT'.isHopfIdeal
  have _ := hT'.isDomain
  obtain ⟨g, hg⟩ := maximalTori_conjugate I' hT' I hT
  refine ⟨charLatticeEquivOfComap (conjBialgEquiv g) I I' (fun a => ?_),
    charLatticeEquivOfComap_image_rootSet (conjBialgEquiv g) I I' _ hT.isTorus hT'.isTorus⟩
  rw [← hg]; rfl

end Conjugacy

section Model

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {n : ℕ} {t : SimpleDynkinType} (M : ClassicalRoots.Model n t)

/-- If one maximal torus `T₀` has root set `M.Φ` in some coordinates `φ₀`, so does every maximal
torus (in other coordinates). -/
theorem exists_equiv_image_rootSet_eq_model {I₀ I : Ideal A} [I₀.IsHopfIdeal k]
    [IsDomain (A ⧸ I₀)] [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT₀ : IsMaxTorusIdeal k A I₀)
    (hT : IsMaxTorusIdeal k A I) (φ₀ : CharLattice k I₀ ≃+ (Fin n → ℤ))
    (hΦ₀ : φ₀ '' rootSet I₀ hT₀.isTorus = M.Φ) :
    ∃ φ : CharLattice k I ≃+ (Fin n → ℤ), φ '' rootSet I hT.isTorus = M.Φ := by
  obtain ⟨ψ, hψ⟩ := exists_charLatticeEquiv_image_rootSet (k := k) hT₀ hT
  refine ⟨ψ.trans φ₀, ?_⟩
  rw [AddEquiv.coe_trans, Set.image_comp, hψ, hΦ₀]

/-- **Dynkin type of a classical group is independent of the maximal torus.** -/
theorem isOfDynkinType_of_model_of_maxTorus {I₀ I : Ideal A} [I₀.IsHopfIdeal k]
    [IsDomain (A ⧸ I₀)] [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hT₀ : IsMaxTorusIdeal k A I₀) (hT : IsMaxTorusIdeal k A I)
    (hred : IsReductive k (Spec[k] A))
    (φ₀ : CharLattice k I₀ ≃+ (Fin n → ℤ)) (hΦ₀ : φ₀ '' rootSet I₀ hT₀.isTorus = M.Φ) :
    IsOfDynkinType I hred hT t := by
  obtain ⟨φ, hφ⟩ := exists_equiv_image_rootSet_eq_model (k := k) M hT₀ hT φ₀ hΦ₀
  exact isOfDynkinType_of_model I hred hT M φ hφ

/-- **Simple connectedness of a classical group is independent of the maximal torus.** -/
theorem isSimplyConnected_of_model_of_maxTorus {I₀ I : Ideal A} [I₀.IsHopfIdeal k]
    [IsDomain (A ⧸ I₀)] [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hT₀ : IsMaxTorusIdeal k A I₀) (hT : IsMaxTorusIdeal k A I)
    (hred : IsReductive k (Spec[k] A))
    (φ₀ : CharLattice k I₀ ≃+ (Fin n → ℤ)) (hΦ₀ : φ₀ '' rootSet I₀ hT₀.isTorus = M.Φ)
    (hcor : Submodule.span ℤ (ClassicalRoots.coroot '' M.Φ) = ⊤) :
    IsSimplyConnected I hred hT := by
  obtain ⟨φ, hφ⟩ := exists_equiv_image_rootSet_eq_model (k := k) M hT₀ hT φ₀ hΦ₀
  exact isSimplyConnected_of_model I hred hT M φ hφ hcor

end Model

end GroupScheme
end AlgebraicGeometry

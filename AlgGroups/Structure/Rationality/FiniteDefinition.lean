import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableClosure
import AlgGroups.Structure.Rationality.GaloisConjugation
import AlgGroups.Structure.Rationality.ScalarExtension

/-! # Finite Galois fields of definition for cocharacters -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A]
  {c : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)

theorem RationalAt.separable [Algebra.IsSeparable F E] (hc : RationalAt E c) :
    RationalAt Sep c := by
  intro a n
  obtain ⟨r,hr⟩ := hc a n
  exact ⟨⟨algebraMap E k r, (map_mem_separableClosure_iff (IsScalarTower.toAlgHom F E k)).mpr
    (Algebra.IsSeparable.isSeparable F r)⟩, hr⟩

private theorem laurent_range (L : IntermediateField F k) (p : GmHopf k)
    (h : ∀ n, p.coeff n ∈ L) : p ∈ (laurentMap F L.val).range := by
  let r : ℤ → L := fun n => ⟨p.coeff n, h n⟩
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.coeff.support r fun n hn => ?_), ?_⟩
  · rw [Finsupp.mem_support_iff]
    exact fun hz => hn (Subtype.ext hz)
  · ext n
    exact (laurentMap_coeff F L.val _ n).trans (by rw [AddMonoidAlgebra.coeff_ofCoeff,Finsupp.onFinset_apply]; rfl)

/-- A cocharacter over the separable closure already descends to a finite
Galois extension. Only finitely many Laurent coefficients are needed. -/
theorem RationalAt.finite_field [Normal F k]
    [Algebra.FiniteType F A] (hc : RationalAt Sep c) :
    ∃ L : IntermediateField F k, FiniteDimensional F L ∧ IsGalois F L ∧ RationalAt L c := by
  classical
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := F) (A := A)
  let f : A →ₐ[F] GmHopf k := ((cocharAlg (A := Gr) k c).restrictScalars F).comp
    Algebra.TensorProduct.includeRight
  let T := S.biUnion fun a => (f a).coeff.support.image (f a).coeff
  let D := IntermediateField.adjoin F (T : Set k)
  have : Algebra.IsSeparable F D := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable F k).mpr
    intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r,hr⟩ := hc a n
    change IsSeparable F ((cocharAlg (A := Gr) k c (1 ⊗ₜ[F] a)).coeff n)
    rw [hr]
    exact r.2
  have : FiniteDimensional F D := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.normalClosure F D k
  refine ⟨L, inferInstance, inferInstance, ?_⟩
  have hle : Algebra.adjoin F (S : Set A) ≤ (laurentMap F L.val).range.comap f := by
    apply Algebra.adjoin_le
    intro a ha
    apply laurent_range
    intro n
    change (f a).coeff n ∈ L
    by_cases h : (f a).coeff n = 0
    · rw [h]; exact L.zero_mem
    apply IntermediateField.le_normalClosure (K := D)
    apply IntermediateField.subset_adjoin
    exact Finset.mem_biUnion.mpr ⟨a,ha, Finset.mem_image.mpr ⟨n,Finsupp.mem_support_iff.mpr h,rfl⟩⟩
  rw [hS] at hle
  intro a n
  obtain ⟨p,hp⟩ := hle (show a ∈ (⊤ : Subalgebra F A) from trivial)
  change laurentMap F L.val p = f a at hp
  change ∃ r : L, (f a).coeff n = algebraMap L k r
  rw [← hp, laurentMap_coeff]
  exact ⟨_,rfl⟩

variable [Normal F E]

theorem RationalAt.twist (γ : k ≃ₐ[F] k) (hc : RationalAt E c) :
    RationalAt E (twistCochar γ c) := by
  intro a n
  obtain ⟨x,hx⟩ := hc a n
  refine ⟨γ.restrictNormal E x, ?_⟩
  rw [twistCochar_coeff, hx, AlgEquiv.restrictNormal_commutes]

theorem RationalAt.twist_eq [IsAlgClosed k] (hc : RationalAt E c)
    {γ δ : k ≃ₐ[F] k} (he : γ.restrictNormal E = δ.restrictNormal E) :
    twistCochar γ c = twistCochar δ c := by
  apply cochar_ext_eval
  intro t
  apply (extPts F k A k).injective
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  rw [extPts_apply,extPts_apply,cocharEval_apply,cocharEval_apply]
  apply congrArg (laurentEvalT k t)
  ext n
  obtain ⟨r,hr⟩ := hc a n
  rw [twistCochar_coeff, twistCochar_coeff, hr, ← AlgEquiv.restrictNormal_commutes,
    he, AlgEquiv.restrictNormal_commutes]

end AlgebraicGeometry.GroupScheme

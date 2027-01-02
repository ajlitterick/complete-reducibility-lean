/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DatumPrimes
import AlgGroups.Structure.Levi.LeviParabolic

/-!
# The root datum of a connected reductive group

The root datum of a connected reductive group `G = Spec A` with maximal torus `T = Spec (A ⧸ I)`, as a Mathlib
`RootDatum`. The results on root data which do not involve a group are in `AlgGroups.RootData`: `LatticeRootDatum`,
`Bases`, `HighestRoots`, `ConnectionIndex` and `DatumPrimes`.

* `reductiveRootDatum`: the root datum of `(G, T)`, from the reflection datum `weylRootDatum`.
* `weylGroupEquivRootDatum`: the Weyl group `W(G, T)` maps isomorphically onto the Weyl group of the root datum,
  compatibly with the actions on `X(T)` and `Y(T)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix

open scoped TensorProduct Matrix MonoidalCategory

open ReflectionParabolic

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Specialisation to a connected reductive group `(G, T)` -/

section ReductiveGroupRootDatum

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsDomain A] in
omit [Algebra.FiniteType k A] [IsDomain (A ⧸ I)] in
lemma moduleFinite_charLattice (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    Module.Finite ℤ (CharLattice k I) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_charLattice_addEquiv I hT
  exact Module.Finite.equiv e.symm.toIntLinearEquiv

lemma moduleFinite_cocharLattice
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    Module.Finite ℤ (CocharLattice k I) := by
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT
  exact Module.Finite.equiv (addMonoidHomIntLinearEquiv (CharLattice k I)).symm

lemma faithfulSMul_weylGroup_charLattice (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    FaithfulSMul (WeylGroup k I) (CharLattice k I) := by
  have : FaithfulSMul (WeylGroup k I) (CocharLattice k I) :=
    faithfulSMul_weylGroup_cocharLattice I hT
  constructor
  intro w₁ w₂ h
  apply eq_of_smul_eq_smul (α := CocharLattice k I)
  intro y
  refine AddMonoidHom.ext fun (x : CharLattice k I) => ?_
  change y (w₁⁻¹ • x) = y (w₂⁻¹ • x)
  have hinv : w₁⁻¹ • x = w₂⁻¹ • x := by
    have h1 : w₁ • (w₂⁻¹ • x) = x := by
      have := h (w₂⁻¹ • x)
      rwa [smul_inv_smul] at this
    have h2 := congrArg (w₁⁻¹ • ·) h1
    simpa [inv_smul_smul] using h2.symm
  rw [hinv]

variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- **The Mathlib `RootDatum` of a connected reductive group `G = Spec A` with maximal torus
`T = Spec (A ⧸ I)`.** Its character lattice is `CharLattice k I`, its cocharacter lattice is
`CocharLattice k I`, its roots are `rootSet I hT.isTorus`, and its coroots are the coroots
from `weylRootDatum I hred hT`. -/
noncomputable def reductiveRootDatum :
    RootDatum (rootSet I hT.isTorus) (CharLattice k I) (CocharLattice k I) :=
  letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  (weylRootDatum I hred hT).toRootDatum

lemma finite_rootSet_subtype
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k] (hT : IsMaxTorusIdeal k A I)
    : Finite (rootSet I hT.isTorus) :=
  (finite_rootSet I hT.isTorus).to_subtype

lemma isReduced_reductiveRootDatum : (reductiveRootDatum I hred hT).IsReduced := by
  let : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  let : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  let : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  exact (weylRootDatum I hred hT).isReduced_toRootDatum fun α hα β hβ m n hm hmn =>
    eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα hβ hm hmn

lemma isCrystallographic_reductiveRootDatum :
    (reductiveRootDatum I hred hT).IsCrystallographic := inferInstance

/-- The Weyl group `W(G, T)` is canonically isomorphic to the Mathlib Weyl group of
`reductiveRootDatum I hred hT`. -/
noncomputable def weylGroupEquivRootDatum :
    WeylGroup k I ≃* (reductiveRootDatum I hred hT).weylGroup := by
  letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  letI : FaithfulSMul (WeylGroup k I) (CharLattice k I) :=
    faithfulSMul_weylGroup_charLattice I hT.isTorus
  have hgen : Subgroup.closure ((weylRootDatum I hred hT).s '' (weylRootDatum I hred hT).Φ) = ⊤ := by
    obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
    rw [eq_top_iff, ← closure_weyl_simple_reflections_eq_top I hred hT hy]
    exact Subgroup.closure_mono (Set.image_mono LatticeReflectionDatum.simple_subset)
  let φ := (weylRootDatum I hred hT).toRootDatumAut
  have hrange : φ.range = (reductiveRootDatum I hred hT).weylGroup :=
    (weylRootDatum I hred hT).range_toRootDatumAut hgen
  let e1 : WeylGroup k I ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => (weylRootDatum I hred hT).toRootDatumAut_injective (congrArg Subtype.val h),
       φ.rangeRestrict_surjective⟩
  exact e1.trans (MulEquiv.subgroupCongr hrange)

lemma weylGroupEquivRootDatum_coe (w : WeylGroup k I) :
    letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
    letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
    letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
    (weylGroupEquivRootDatum I hred hT w : RootPairing.Aut (reductiveRootDatum I hred hT)) =
      (weylRootDatum I hred hT).toRootDatumAut w := rfl

@[simp]
lemma weylGroupEquivRootDatum_weightMap (w : WeylGroup k I) (x : CharLattice k I) :
    (weylGroupEquivRootDatum I hred hT w : RootPairing.Aut (reductiveRootDatum I hred hT)).weightMap x =
      w • x := rfl

lemma weylGroupEquivRootDatum_coweightMap (w : WeylGroup k I) (y : CocharLattice k I) :
    (weylGroupEquivRootDatum I hred hT w : RootPairing.Aut (reductiveRootDatum I hred hT)).coweightMap y =
      w⁻¹ • y := by
  ext x
  change y (w • x) = y ((w⁻¹)⁻¹ • x)
  rw [inv_inv]

lemma weylGroupEquivRootDatum_s (α : rootSet I hT.isTorus) :
    (weylGroupEquivRootDatum I hred hT ((weylRootDatum I hred hT).s α.1) :
        RootPairing.Aut (reductiveRootDatum I hred hT)) =
      RootPairing.Equiv.reflection (reductiveRootDatum I hred hT) α := by
  let : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  let : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  let : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  exact (weylRootDatum I hred hT).toRootDatumAut_s α

end ReductiveGroupRootDatum

/-! ### Group-level prime predicates for a connected reductive group `(G, T)` -/

section ReductiveGroupPrimes

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- `p` is a bad prime for the connected reductive group `(G, T)`. -/
def IsBadPrimeGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsBadPrimeRootDatum (reductiveRootDatum I hred hT) p

/-- `p` is a good characteristic for the connected reductive group `(G, T)`. -/
def IsGoodCharGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsGoodCharRootDatum (reductiveRootDatum I hred hT) p

/-- `p` is a very good characteristic for the connected reductive group `(G, T)`. -/
def IsVeryGoodCharGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsVeryGoodCharRootDatum (reductiveRootDatum I hred hT) p

/-- `p` is a torsion prime of the root system `Φ(G, T)`. -/
def IsTorsionPrimeGroupRootSystem (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsTorsionPrimeRootSystem (reductiveRootDatum I hred hT) p

/-- `p` is a torsion prime of the connected reductive group `(G, T)` (Steinberg 1975):
either a torsion prime of `Φ(G, T)`, or `Y(T) ⧸ ℤΦ(G, T)^∨` has `p`-torsion. -/
def IsTorsionPrimeGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsTorsionPrimeRootDatum (reductiveRootDatum I hred hT) p

end ReductiveGroupPrimes

end GroupScheme
end AlgebraicGeometry

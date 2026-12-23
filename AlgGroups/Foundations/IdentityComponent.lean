import AlgGroups.Foundations.SubgroupOrder
import AlgGroups.Foundations.Representations
import AlgGroups.Foundations.GLReductive.Smooth
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Linearization, Nullstellensatz, Zariski closure, and the identity component `G°`

This file combines the foundational affine algebraic group scheme toolkit over `k = k̄`
(Nullstellensatz, geometric integrality/smoothness, affine group scheme dictionary, Zariski
closure, linearization into `GL_m`) with the theory of the identity component `G°` (translations,
Zariski's lemma, normality on `k`-points, and `identityComponent k A`).
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section LinearizationModule
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct Matrix
/-! ### 1. Tensor basis coordinates, Nullstellensatz, and geometric properties -/

section TensorCoordinates

variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- Given a `k`-basis `b : Module.Basis idx k B` and an index `i : idx`, the `i`-th coordinate
projection `A ⊗[k] B →ₗ[k] A` sending `a ⊗ y ↦ (b.coord i y) • a`. -/
noncomputable def tensorBasisCoord {idx : Type*} (b : Module.Basis idx k B) (i : idx) :
    A ⊗[k] B →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ (b.coord i).lTensor A

@[simp]
lemma tensorBasisCoord_tmul {idx : Type*} (b : Module.Basis idx k B) (i : idx) (a : A) (y : B) :
    tensorBasisCoord b i (a ⊗ₜ[k] y) = b.coord i y • a := by
  simp [tensorBasisCoord, TensorProduct.rid_tmul]

/-- Every element `x ∈ A ⊗[k] B` expands as a finite sum `∑ i ∈ s, tensorBasisCoord b i x ⊗ b i`. -/
lemma eq_sum_tensorBasisCoord {idx : Type*} (b : Module.Basis idx k B) (x : A ⊗[k] B) :
    ∃ s : Finset idx, x = ∑ i ∈ s, tensorBasisCoord b i x ⊗ₜ[k] b i := by
  classical
  have hadd : ∀ {x y : A ⊗[k] B},
      (∃ sx : Finset idx, x = ∑ i ∈ sx, tensorBasisCoord b i x ⊗ₜ[k] b i) →
      (∃ sy : Finset idx, y = ∑ i ∈ sy, tensorBasisCoord b i y ⊗ₜ[k] b i) →
      ∃ s : Finset idx, x + y = ∑ i ∈ s, tensorBasisCoord b i (x + y) ⊗ₜ[k] b i := by
    intro x y ⟨sx, hxs⟩ ⟨sy, hys⟩
    refine ⟨sx ∪ sy, ?_⟩
    have hzero : ∀ {z : A ⊗[k] B} {sz : Finset idx},
        z = ∑ i ∈ sz, tensorBasisCoord b i z ⊗ₜ[k] b i →
        ∀ j, j ∉ sz → tensorBasisCoord b j z = 0 := by
      intro z sz hz j hj
      conv_lhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : j ≠ i := fun h => hj (h ▸ hi)
      simp [tensorBasisCoord_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne]
    have hx' : x = ∑ i ∈ sx ∪ sy, tensorBasisCoord b i x ⊗ₜ[k] b i := by
      conv_lhs => rw [hxs]
      refine Finset.sum_subset Finset.subset_union_left fun i _ hix => ?_
      rw [hzero hxs i hix, TensorProduct.zero_tmul]
    have hy' : y = ∑ i ∈ sx ∪ sy, tensorBasisCoord b i y ⊗ₜ[k] b i := by
      conv_lhs => rw [hys]
      refine Finset.sum_subset Finset.subset_union_right fun i _ hiy => ?_
      rw [hzero hys i hiy, TensorProduct.zero_tmul]
    conv_lhs => rw [hx', hy']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, TensorProduct.add_tmul]
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    refine ⟨(b.repr y).support, ?_⟩
    have hy : y = ∑ i ∈ (b.repr y).support, b.repr y i • b i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr y).symm
    conv_lhs => rw [hy]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', tensorBasisCoord_tmul,
      Module.Basis.coord_apply]
  | add x y hx hy => exact hadd hx hy

/-- If all basis coordinate projections of `x ∈ A ⊗[k] B` vanish, then `x = 0`. -/
lemma eq_zero_of_forall_tensorBasisCoord_eq_zero {idx : Type*} (b : Module.Basis idx k B)
    {x : A ⊗[k] B} (h : ∀ i, tensorBasisCoord b i x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := eq_sum_tensorBasisCoord b x
  rw [hs]
  exact Finset.sum_eq_zero fun i _ => by rw [h i, TensorProduct.zero_tmul]

end TensorCoordinates

section TensorEvalLeft

variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Left evaluation `A ⊗[k] B →ₐ[k] B` induced by an algebra homomorphism `φ : A →ₐ[k] k`. -/
noncomputable def evalLeftAlgHom (φ : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B :=
  Algebra.TensorProduct.lift ((Algebra.ofId k B).comp φ) (AlgHom.id k B)
    (fun _ _ => Commute.all _ _)

@[simp]
lemma evalLeftAlgHom_tmul (φ : A →ₐ[k] k) (a : A) (y : B) :
    evalLeftAlgHom φ (a ⊗ₜ[k] y) = φ a • y := by
  simp [evalLeftAlgHom, Algebra.smul_def]

/-- Basis coordinates commute with left evaluation `evalLeftAlgHom φ`. -/
lemma basis_coord_evalLeftAlgHom {idx : Type*} (b : Module.Basis idx k B) (φ : A →ₐ[k] k)
    (i : idx) (x : A ⊗[k] B) :
    b.coord i (evalLeftAlgHom φ x) = φ (tensorBasisCoord b i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simp [evalLeftAlgHom_tmul, tensorBasisCoord_tmul, map_smul, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- The tensor product of two nontrivial algebras over a field `k` is nontrivial. -/
lemma nontrivial_tensorProduct_of_field [Nontrivial A] [Nontrivial B] :
    Nontrivial (A ⊗[k] B) := by
  have h1A : (1 : A) ≠ 0 := one_ne_zero
  have h1B : (1 : B) ≠ 0 := one_ne_zero
  let bA := Module.Basis.ofVectorSpace k A
  let bB := Module.Basis.ofVectorSpace k B
  obtain ⟨i, hi⟩ : ∃ i, bA.coord i (1 : A) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : bA.repr (1 : A) = 0 := Finsupp.ext hall
    exact h1A (bA.repr.injective (by simp [h0]))
  obtain ⟨j, hj⟩ : ∃ j, bB.coord j (1 : B) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : bB.repr (1 : B) = 0 := Finsupp.ext hall
    exact h1B (bB.repr.injective (by simp [h0]))
  let f : A ⊗[k] B →ₗ[k] k :=
    (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map (bA.coord i) (bB.coord j)
  refine nontrivial_of_ne (1 ⊗ₜ[k] 1) 0 fun h => ?_
  have hf := congrArg f h
  simp only [f, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, smul_eq_mul, map_zero] at hf
  exact mul_ne_zero hi hj hf

end TensorEvalLeft

section Nullstellensatz

variable {k : Type u} [Field k]

/-- Over an algebraically closed field `k`, a nonzero element of a finitely generated reduced
`k`-algebra `A` is nonzero at some `k`-algebra homomorphism `A →ₐ[k] k`. -/
theorem exists_algHom_ne_zero_of_isReduced [IsAlgClosed k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] {a : A} (ha : a ≠ 0) :
    ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by
  by_contra h
  push Not at h
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap (A := k) (B := A)).mpr inferInstance
  have hzero : ClosedSubgroupScheme.sectionsPullback (A := ↧A) (𝟙 (Spec ↧A)) a = 0 := by
    refine ClosedSubgroupScheme.sectionsPullback_eq_zero_of_forall_points
      (X := Spec ↧A) (s := Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (u := 𝟙 (Spec ↧A)) (Category.id_comp _) a ?_
    intro p hp
    let ψ : CommRingCat.of A ⟶ CommRingCat.of k := Spec.preimage (p ≫ 𝟙 (Spec ↧A))
    have hψk : CommRingCat.ofHom (algebraMap k A) ≫ ψ = 𝟙 (CommRingCat.of k) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Category.comp_id, Spec.map_id]
      exact hp
    let φ : A →ₐ[k] k :=
      { toRingHom := ψ.hom
        commutes' := fun c => congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom c) hψk }
    exact h φ
  have ha0 : a = 0 := by
    have h1 : (Scheme.ΓSpecIso ↧A).inv a = 0 := by
      simpa [ClosedSubgroupScheme.sectionsPullback] using hzero
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso ↧A).inv).1).mp h1
  exact ha ha0

/-- **Hilbert's Nullstellensatz (algebraic form)**: in a finitely generated algebra `A` over an
algebraically closed field `k`, any element killed by every `k`-algebra homomorphism `A →ₐ[k] k`
is nilpotent. -/
theorem isNilpotent_of_forall_algHom_eq_zero [IsAlgClosed k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {a : A} (h : ∀ φ : A →ₐ[k] k, φ a = 0) :
    IsNilpotent a := by
  let I : Ideal A := nilradical A
  have : _root_.IsReduced (A ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical ⊥)
  have hmk : Ideal.Quotient.mkₐ k I a = 0 := by
    by_contra hne
    obtain ⟨ψ, hψ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A ⧸ I) hne
    exact hψ (h (ψ.comp (Ideal.Quotient.mkₐ k I)))
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk

/-- Over an algebraically closed field `k`, the tensor product of a finitely generated reduced
`k`-algebra with any reduced `k`-algebra is reduced. -/
theorem isReduced_tensorProduct_of_isAlgClosed [IsAlgClosed k] {A B : Type u}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [Algebra k B] [_root_.IsReduced B] :
    _root_.IsReduced (A ⊗[k] B) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hne
  let b := Module.Basis.ofVectorSpace k B
  have hcoord : ∃ i, tensorBasisCoord b i x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (eq_zero_of_forall_tensorBasisCoord_eq_zero b hall)
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hi
  have hnil : IsNilpotent (evalLeftAlgHom φ x) := hx.map (evalLeftAlgHom φ)
  have hev0 : evalLeftAlgHom φ x = 0 := IsNilpotent.eq_zero hnil
  have h0 : b.coord i (evalLeftAlgHom φ x) = 0 := by rw [hev0, map_zero]
  rw [basis_coord_evalLeftAlgHom] at h0
  exact hφ h0

/-- Over an algebraically closed field `k`, the tensor product of a finitely generated integral
domain `k`-algebra with any integral domain `k`-algebra is an integral domain. -/
theorem isDomain_tensorProduct_of_isAlgClosed [IsAlgClosed k] {A B : Type u}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A]
    [CommRing B] [Algebra k B] [IsDomain B] :
    IsDomain (A ⊗[k] B) := by
  have : Nontrivial (A ⊗[k] B) := nontrivial_tensorProduct_of_field (k := k) (A := A) (B := B)
  have : NoZeroDivisors (A ⊗[k] B) := ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    obtain ⟨hx, hy⟩ := h
    let b := Module.Basis.ofVectorSpace k B
    have hxi : ∃ i, tensorBasisCoord b i x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (eq_zero_of_forall_tensorBasisCoord_eq_zero b hall)
    have hyj : ∃ j, tensorBasisCoord b j y ≠ 0 := by
      by_contra hall; push Not at hall
      exact hy (eq_zero_of_forall_tensorBasisCoord_eq_zero b hall)
    obtain ⟨i, hi⟩ := hxi
    obtain ⟨j, hj⟩ := hyj
    have hmul : tensorBasisCoord b i x * tensorBasisCoord b j y ≠ 0 := mul_ne_zero hi hj
    obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hmul
    rw [map_mul] at hφ
    have hx0 : evalLeftAlgHom φ x ≠ 0 := fun h0 => by
      have := congrArg (b.coord i) h0
      rw [basis_coord_evalLeftAlgHom, map_zero] at this
      exact (left_ne_zero_of_mul hφ) this
    have hy0 : evalLeftAlgHom φ y ≠ 0 := fun h0 => by
      have := congrArg (b.coord j) h0
      rw [basis_coord_evalLeftAlgHom, map_zero] at this
      exact (right_ne_zero_of_mul hφ) this
    have hprod : evalLeftAlgHom φ x * evalLeftAlgHom φ y = 0 := by
      rw [← map_mul, hxy, map_zero]
    exact mul_ne_zero hx0 hy0 hprod⟩
  exact NoZeroDivisors.to_isDomain _

/-- Over an algebraically closed field `k`, `Spec A ⟶ Spec k` is geometrically reduced whenever
`A` is finitely generated and reduced. -/
theorem geometricallyReduced_spec_of_isAlgClosed [IsAlgClosed k] {A : Type u}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  have : _root_.IsReduced (A ⊗[k] K) := isReduced_tensorProduct_of_isAlgClosed (k := k)
  exact isReduced_of_isOpenImmersion (pullbackSpecIso k A K).hom

/-- Over an algebraically closed field `k`, `Spec A ⟶ Spec k` is geometrically irreducible whenever
`A` is a finitely generated integral domain. -/
theorem geometricallyIrreducible_spec_of_isAlgClosed [IsAlgClosed k] {A : Type u}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A] :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  rw [geometricallyIrreducible_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  have : IsDomain (A ⊗[k] K) := isDomain_tensorProduct_of_isAlgClosed (k := k)
  exact (pullbackSpecIso k A K).hom.homeomorph.irreducibleSpace_iff.mpr inferInstance

/-- Over an algebraically closed field `k`, `Spec A ⟶ Spec k` is geometrically integral whenever
`A` is a finitely generated integral domain. -/
theorem geometricallyIntegral_spec_of_isAlgClosed [IsAlgClosed k] {A : Type u}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A] :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  have : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    geometricallyReduced_spec_of_isAlgClosed (k := k) (A := A)
  have : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    geometricallyIrreducible_spec_of_isAlgClosed (k := k) (A := A)
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- Over an algebraically closed field `k`, `Spec A ⟶ Spec k` is geometrically connected whenever
`A` is a finitely generated integral domain. -/
theorem geometricallyConnected_spec_of_isAlgClosed [IsAlgClosed k] {A : Type u}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  have : IsDomain (A ⊗[k] K) := isDomain_tensorProduct_of_isAlgClosed (k := k)
  have : IrreducibleSpace (Spec ↧(A ⊗[k] K)) := inferInstance
  have : ConnectedSpace (Spec ↧(A ⊗[k] K)) := inferInstance
  exact (pullbackSpecIso k A K).hom.homeomorph.connectedSpace_iff.mpr inferInstance

/-- Over an algebraically closed field `k`, an affine finite-type group scheme `Spec A` is smooth
if and only if `A` is reduced. -/
theorem isSmooth_spec_iff_isReduced_of_isAlgClosed [IsAlgClosed k] {A : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] :
    Smooth ((Spec ↧A).asOver (Spec ↧k)).hom ↔ _root_.IsReduced A := by
  constructor
  · intro h
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) at h
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h
    have : Algebra.Smooth k A := (RingHom.smooth_algebraMap (R := k) (S := A)).mp h
    exact Algebra.Smooth.isReduced_of_field k A
  · intro _
    have : GeometricallyReduced ((Spec ↧A).asOver (Spec ↧k)).hom :=
      geometricallyReduced_spec_of_isAlgClosed (k := k) (A := A)
    have : LocallyOfFiniteType ((Spec ↧A).asOver (Spec ↧k)).hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := k) (B := A)).mpr inferInstance
    exact isSmooth_of_grpObj ((Spec ↧A).asOver (Spec ↧k))

/-- Over an algebraically closed field `k`, every reduced affine finite-type group scheme `Spec A`
is smooth. -/
theorem isSmooth_spec_of_isReduced_of_isAlgClosed [IsAlgClosed k] {A : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    Smooth ((Spec ↧A).asOver (Spec ↧k)).hom :=
  (isSmooth_spec_iff_isReduced_of_isAlgClosed (k := k) (A := A)).mpr inferInstance

/-- Any smooth morphism `f : X ⟶ Y` is geometrically reduced. -/
theorem geometricallyReduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  rw [geometricallyReduced_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  exact isReduced_of_smooth_of_field (pullback.snd f y)

end Nullstellensatz

/-! ### 2. Affine group scheme dictionary -/

section AffineDictionary

/-- Every affine group scheme `G` over `Spec R` is isomorphic as a group scheme to `Spec A` for a
commutative `R`-Hopf algebra `A`. -/
theorem exists_hopfAlgebra_iso {R : Type u} [CommRing R]
    (G : Over (Spec ↧R)) [GrpObj G] [IsAffine G.left] :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra R A)
      (e : G ≅ (Spec ↧A).asOver (Spec ↧R)), IsMonHom e.hom ∧ IsMonHom e.inv := by
  have hess : (hopfSpec ↧R).essImage (Grp.mk G) := (essImage_hopfSpec (R := ↧R)).mpr inferInstance
  let X : (CommHopfAlgCat R)ᵒᵖ := hess.witness
  let eGrp : (hopfSpec ↧R).obj X ≅ Grp.mk G := hess.getIso
  let A : Type u := X.unop
  let _ : CommRing A := X.unop.commRing
  let _ : HopfAlgebra R A := X.unop.hopfAlgebra
  let e1 : (Spec ↧A).asOver (Spec ↧R) ≅ G := (Grp.forget (Over (Spec ↧R))).mapIso eGrp
  have he1 : IsMonHom e1.hom := eGrp.hom.hom.isMonHom_hom
  have he1inv : IsMonHom e1.inv := eGrp.inv.hom.isMonHom_hom
  exact ⟨A, inferInstance, inferInstance, e1.symm, he1inv, he1⟩

/-- If `G ≅ Spec A` over `Spec R` and `G` is locally of finite type over `Spec R`, then `A` is a
finitely generated `R`-algebra. -/
lemma algebraFiniteType_of_iso_spec {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {G : Over (Spec ↧R)} [LocallyOfFiniteType G.hom]
    (e : G ≅ (Spec ↧A).asOver (Spec ↧R)) : Algebra.FiniteType R A := by
  have h1 : LocallyOfFiniteType ((Spec ↧A).asOver (Spec ↧R)).hom := by
    have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
    rw [← Over.w e.inv]
    infer_instance
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R A))) at h1
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
  exact (RingHom.finiteType_algebraMap (A := R) (B := A)).mp h1

/-- The comorphism `B →ₐc[R] A` of a group scheme homomorphism `Spec A ⟶ Spec B` over `Spec R`. -/
noncomputable def comorph {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B]
    (φ : (Spec ↧A).asOver (Spec ↧R) ⟶ (Spec ↧B).asOver (Spec ↧R)) [IsMonHom φ] :
    B →ₐc[R] A :=
  let fGrp : (hopfSpec ↧R).obj (.op (.of R A)) ⟶ (hopfSpec ↧R).obj (.op (.of R B)) :=
    { hom := { hom := φ, isMonHom_hom := ‹IsMonHom φ› } }
  ((hopfSpec.fullyFaithful (R := ↧R)).preimage fGrp).unop.hom

/-- `Spec.map (comorph φ)` recovers `φ.left`. -/
lemma specMap_comorph {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B]
    (φ : (Spec ↧A).asOver (Spec ↧R) ⟶ (Spec ↧B).asOver (Spec ↧R)) [IsMonHom φ] :
    Spec.map (CommRingCat.ofHom (comorph φ).toAlgHom.toRingHom) = φ.left := by
  let fGrp : (hopfSpec ↧R).obj (.op (.of R A)) ⟶ (hopfSpec ↧R).obj (.op (.of R B)) :=
    { hom := { hom := φ, isMonHom_hom := ‹IsMonHom φ› } }
  have h := (hopfSpec.fullyFaithful (R := ↧R)).map_preimage fGrp
  exact congrArg (fun g => g.hom.hom.left) h

/-- A `BialgHom R B A` induces a group scheme homomorphism `Spec A ⟶ Spec B` over `Spec R`. -/
noncomputable def ofBialgHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B] (f : B →ₐc[R] A) :
    (Spec ↧A).asOver (Spec ↧R) ⟶ (Spec ↧B).asOver (Spec ↧R) :=
  ((hopfSpec ↧R).map (CommHopfAlgCat.ofHom f).op).hom.hom

instance isMonHom_ofBialgHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B] (f : B →ₐc[R] A) : IsMonHom (ofBialgHom f) :=
  (((hopfSpec ↧R).map (CommHopfAlgCat.ofHom f).op).hom).isMonHom_hom

@[simp]
lemma ofBialgHom_left {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B] (f : B →ₐc[R] A) :
    (ofBialgHom f).left = Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom) := rfl

lemma isClosedImmersion_ofBialgHom_of_surjective {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [HopfAlgebra R A] [HopfAlgebra R B]
    (f : B →ₐc[R] A) (hf : Function.Surjective f) :
    IsClosedImmersion (ofBialgHom f).left := by
  rw [ofBialgHom_left]
  exact IsClosedImmersion.spec_of_surjective _ hf

/-- Over a field `k`, the kernel of a bialgebra homomorphism `f : B →ₐc[k] A` between commutative
Hopf algebras is a Hopf ideal. -/
instance isHopfIdeal_ker_bialgHom {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (f : B →ₐc[k] A) :
    (RingHom.ker f.toAlgHom.toRingHom).IsHopfIdeal k := by
  let I : Ideal B := RingHom.ker f.toAlgHom.toRingHom
  have hcounit : ∀ ⦃x : B⦄, x ∈ I → Coalgebra.counit (R := k) x = 0 := by
    intro x hx
    have hfx : f x = 0 := hx
    have h1 := LinearMap.congr_fun f.counit_comp x
    simp only [LinearMap.comp_apply] at h1
    change Coalgebra.counit (R := k) (f x) = Coalgebra.counit (R := k) x at h1
    rw [hfx, map_zero] at h1
    exact h1.symm
  have hcomul : ∀ ⦃x : B⦄, x ∈ I →
      TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ
        (Coalgebra.comul (R := k) x) = 0 := by
    intro x hx
    let mkI : B →ₗ[k] (B ⧸ I) := (Ideal.Quotient.mkₐ k I).toLinearMap
    change TensorProduct.map mkI mkI (Coalgebra.comul (R := k) x) = 0
    let g : (B ⧸ I) →ₗ[k] A := (Ideal.Quotient.liftₐ I f.toAlgHom (fun _ hy => hy)).toLinearMap
    have hg_inj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
    have hmap_inj : Function.Injective (TensorProduct.map g g) := by
      have h1 : TensorProduct.map g g = g.rTensor A ∘ₗ g.lTensor (B ⧸ I) := by
        apply TensorProduct.ext'; intro a b; rfl
      rw [h1]
      exact (Module.Flat.rTensor_preserves_injective_linearMap g hg_inj).comp
        (Module.Flat.lTensor_preserves_injective_linearMap g hg_inj)
    apply hmap_inj
    rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hcomp : g ∘ₗ mkI = f.toLinearMap := by
      ext y; rfl
    rw [hcomp]
    have hfcom := LinearMap.congr_fun f.map_comp_comul x
    simp only [LinearMap.comp_apply] at hfcom
    change TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) x) =
      Coalgebra.comul (R := k) (f x) at hfcom
    rw [hfcom, show f x = 0 from hx, map_zero]
  have hanti : ∀ ⦃x : B⦄, x ∈ I → HopfAlgebra.antipode k x ∈ I := by
    intro x hx
    change f (HopfAlgebra.antipode k x) = 0
    have hL : f.toAlgHom.convPostcomp (WithConv.toConv (HopfAlgebra.antipode k)) *
        f.toAlgHom.convPostcomp (WithConv.toConv LinearMap.id) = 1 := by
      rw [← map_mul, LinearMap.antipode_mul_id, map_one]
    have hR : f.toCoalgHom.convPrecomp (WithConv.toConv LinearMap.id) *
        f.toCoalgHom.convPrecomp (WithConv.toConv (HopfAlgebra.antipode k)) = 1 := by
      rw [← map_mul, LinearMap.id_mul_antipode, map_one]
    have hmid : f.toAlgHom.convPostcomp (WithConv.toConv LinearMap.id) =
        f.toCoalgHom.convPrecomp (WithConv.toConv LinearMap.id) := by
      apply WithConv.ofConv_injective; ext y; rfl
    rw [hmid] at hL
    have hconv := left_inv_eq_right_inv hL hR
    have hfx := LinearMap.congr_fun (congrArg WithConv.ofConv hconv) x
    change f (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (f x) at hfx
    rw [hfx, show f x = 0 from hx, map_zero]
  exact { counit_eq_zero := hcounit, map_mkQ_comul_eq_zero := hcomul, antipode_mem := hanti }

/-- The scheme-theoretic image of a group scheme homomorphism `φ : Spec A ⟶ Spec B` over a field
`k`, defined as the closed subgroup scheme `Spec (B / ker (comorph φ))` of `Spec B`. -/
noncomputable def ClosedSubgroupScheme.imageClosure {k A B : Type u} [Field k]
    [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B]
    (φ : (Spec ↧A).asOver (Spec ↧k) ⟶ (Spec ↧B).asOver (Spec ↧k)) [IsMonHom φ] :
    ClosedSubgroupScheme ((Spec ↧B).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k B (RingHom.ker (comorph φ).toAlgHom.toRingHom)

/-- Every closed subgroup scheme `H` of `Spec A` over a field `k` is mutually contained with
`ofHopfIdeal k A I` for a Hopf ideal `I` of `A`. -/
theorem ClosedSubgroupScheme.exists_ofHopfIdeal_equiv {k A : Type u} [Field k]
    [CommRing A] [HopfAlgebra k A]
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ (I : Ideal A) (_ : I.IsHopfIdeal k),
      H ≤ ClosedSubgroupScheme.ofHopfIdeal k A I ∧
      ClosedSubgroupScheme.ofHopfIdeal k A I ≤ H := by
  have haffA : IsAffine ((Spec ↧A).asOver (Spec ↧k)).left := inferInstanceAs (IsAffine (Spec ↧A))
  have haff : IsAffine H.carrier.left :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine H.incl.left).1
  obtain ⟨B, _, _, e, he, heinv⟩ := exists_hopfAlgebra_iso (R := k) H.carrier
  let ψ : (Spec ↧B).asOver (Spec ↧k) ⟶ (Spec ↧A).asOver (Spec ↧k) := e.inv ≫ H.incl
  have : IsMonHom ψ := inferInstance
  have hci : IsClosedImmersion ψ.left := by
    have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
    rw [Over.comp_left]
    infer_instance
  let f : A →ₐc[k] B := comorph ψ
  have hsurj : Function.Surjective f := by
    have h1 : Function.Surjective (Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom)).appTop := by
      have h0 := (IsClosedImmersion.isAffine_surjective_of_isAffine ψ.left).2
      rw [← specMap_comorph ψ] at h0
      exact h0
    intro b
    obtain ⟨x, hx⟩ := h1 ((Scheme.ΓSpecIso ↧B).inv b)
    refine ⟨(Scheme.ΓSpecIso ↧A).hom x, ?_⟩
    have hnat : (Scheme.ΓSpecIso ↧B).hom
        ((Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom)).appTop x) = b := by
      simpa using congrArg (Scheme.ΓSpecIso ↧B).hom hx
    have hcomm := congrArg (fun φ : Γ(Spec ↧A, ⊤) ⟶ ↧B => φ x)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toAlgHom.toRingHom))
    simpa [CommRingCat.comp_apply] using hcomm.symm.trans hnat
  let I : Ideal A := RingHom.ker f.toAlgHom.toRingHom
  have : I.IsHopfIdeal k := isHopfIdeal_ker_bialgHom f
  refine ⟨I, inferInstance, ?_, ?_⟩
  · let g : (A ⧸ I) ≃ₐ[k] B := Ideal.quotientKerAlgEquivOfSurjective (f := f.toAlgHom) hsurj
    let gSpec : (Spec ↧B).asOver (Spec ↧k) ⟶ (ofHopfIdeal k A I).carrier :=
      (Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom)).asOver (Spec ↧k)
    refine ⟨e.hom ≫ gSpec, ?_⟩
    ext1
    have hcomp : gSpec.left ≫ (ofHopfIdeal k A I).incl.left = ψ.left := by
      rw [← specMap_comorph ψ]
      change Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I).toRingHom) =
        Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom)
      rw [← Spec.map_comp]
      congr 1
    calc (e.hom ≫ gSpec ≫ (ofHopfIdeal k A I).incl).left
        = e.hom.left ≫ (gSpec.left ≫ (ofHopfIdeal k A I).incl.left) := by simp
      _ = e.hom.left ≫ ψ.left := by rw [hcomp]
      _ = (e.hom ≫ e.inv ≫ H.incl).left := rfl
      _ = H.incl.left := by simp
  · let g : (A ⧸ I) ≃ₐ[k] B := Ideal.quotientKerAlgEquivOfSurjective (f := f.toAlgHom) hsurj
    let gInvSpec : (ofHopfIdeal k A I).carrier ⟶ (Spec ↧B).asOver (Spec ↧k) :=
      (Spec.map (CommRingCat.ofHom g.symm.toAlgHom.toRingHom)).asOver (Spec ↧k)
    refine ⟨gInvSpec ≫ e.inv, ?_⟩
    ext1
    have hcomp : gInvSpec.left ≫ ψ.left = (ofHopfIdeal k A I).incl.left := by
      rw [← specMap_comorph ψ]
      change Spec.map (CommRingCat.ofHom g.symm.toAlgHom.toRingHom) ≫
          Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I).toRingHom)
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext a
      change g.symm (g (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk I a
      exact g.symm_apply_apply _
    calc (gInvSpec ≫ e.inv ≫ H.incl).left
        = gInvSpec.left ≫ ψ.left := rfl
      _ = (ofHopfIdeal k A I).incl.left := hcomp

end AffineDictionary

/-! ### 3. Vanishing ideals, smooth Zariski closure, and reduced subschemes -/

section ZariskiClosure

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

/-- The vanishing ideal of an abstract subgroup `Γ ≤ WithConv (A →ₐ[k] k)` in `A`: all coordinate
functions `a ∈ A` that vanish at every `g ∈ Γ`. -/
def vanishingIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) : Ideal A where
  carrier := {a : A | ∀ g ∈ Γ, g.ofConv a = 0}
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := map_zero _
  smul_mem' c a ha g hg := by
    change g.ofConv (c * a) = 0
    rw [map_mul, ha g hg, mul_zero]

@[simp]
lemma mem_vanishingIdeal_iff (Γ : Subgroup (WithConv (A →ₐ[k] k))) (a : A) :
    a ∈ vanishingIdeal k A Γ ↔ ∀ g ∈ Γ, g.ofConv a = 0 := Iff.rfl

/-- The vanishing ideal of any subgroup `Γ` is radical. -/
lemma isRadical_vanishingIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    (vanishingIdeal k A Γ).IsRadical := by
  intro a ⟨n, hn⟩ g hg
  have h0 : g.ofConv a ^ n = 0 := by rw [← map_pow]; exact hn g hg
  exact eq_zero_of_pow_eq_zero h0

/-- The quotient `A ⧸ vanishingIdeal k A Γ` is reduced. -/
instance isReduced_quotient_vanishingIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    _root_.IsReduced (A ⧸ vanishingIdeal k A Γ) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_vanishingIdeal k A Γ)

/-- Every `g ∈ Γ` descends to a `k`-algebra homomorphism `(A ⧸ vanishingIdeal k A Γ) →ₐ[k] k`. -/
noncomputable def vanishingIdealLift (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Γ) :
    (A ⧸ vanishingIdeal k A Γ) →ₐ[k] k :=
  Ideal.Quotient.liftₐ (vanishingIdeal k A Γ) g.ofConv (fun _ ha => ha g hg)

@[simp]
lemma vanishingIdealLift_mk (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Γ) (a : A) :
    vanishingIdealLift k A Γ hg (Ideal.Quotient.mk (vanishingIdeal k A Γ) a) = g.ofConv a := rfl

/-- An element of `A ⧸ vanishingIdeal k A Γ` killed by all `g ∈ Γ` is zero. -/
lemma eq_zero_of_forall_vanishingIdealLift (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    {x : A ⧸ vanishingIdeal k A Γ}
    (h : ∀ g (hg : g ∈ Γ), vanishingIdealLift k A Γ hg x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (fun g hg => h g hg)

/-- **Key lemma**: the vanishing ideal of ANY subgroup `Γ ≤ WithConv (A →ₐ[k] k)` is a Hopf ideal
of `A`. -/
instance isHopfIdeal_vanishingIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    (vanishingIdeal k A Γ).IsHopfIdeal k := by
  let I := vanishingIdeal k A Γ
  have hcounit : ∀ ⦃x : A⦄, x ∈ I → Coalgebra.counit (R := k) x = 0 := fun x hx =>
    hx 1 Γ.one_mem
  have hanti : ∀ ⦃x : A⦄, x ∈ I → HopfAlgebra.antipode k x ∈ I := fun x hx g hg =>
    hx g⁻¹ (Γ.inv_mem hg)
  have hcomul : ∀ ⦃x : A⦄, x ∈ I →
      TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ
        (Coalgebra.comul (R := k) x) = 0 := by
    intro x hx
    let mkI : A →ₗ[k] (A ⧸ I) := (Ideal.Quotient.mkₐ k I).toLinearMap
    change TensorProduct.map mkI mkI (Coalgebra.comul (R := k) x) = 0
    let z : (A ⧸ I) ⊗[k] (A ⧸ I) := TensorProduct.map mkI mkI (Coalgebra.comul (R := k) x)
    let b := Module.Basis.ofVectorSpace k (A ⧸ I)
    apply eq_zero_of_forall_tensorBasisCoord_eq_zero b
    intro i
    apply eq_zero_of_forall_vanishingIdealLift k A Γ
    intro g₁ hg₁
    rw [← basis_coord_evalLeftAlgHom]
    have hev : evalLeftAlgHom (vanishingIdealLift k A Γ hg₁) z = 0 := by
      apply eq_zero_of_forall_vanishingIdealLift k A Γ
      intro g₂ hg₂
      have hcalc : vanishingIdealLift k A Γ hg₂
          (evalLeftAlgHom (vanishingIdealLift k A Γ hg₁) z) = (g₁ * g₂).ofConv x := by
        have hcomp : ((vanishingIdealLift k A Γ hg₂).comp
            (evalLeftAlgHom (vanishingIdealLift k A Γ hg₁))).toLinearMap ∘ₗ
              TensorProduct.map mkI mkI =
            (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap := by
          apply TensorProduct.ext'
          intro a₁ a₂
          simp [mkI, evalLeftAlgHom_tmul, smul_eq_mul]
          rfl
        exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) x)
      rw [hcalc]
      exact hx (g₁ * g₂) (Γ.mul_mem hg₁ hg₂)
    rw [hev, map_zero]
  exact { counit_eq_zero := hcounit, map_mkQ_comul_eq_zero := hcomul, antipode_mem := hanti }

/-- The Zariski closure of a subgroup `Γ ≤ G(k)` (given as a subgroup of `WithConv (A →ₐ[k] k)`),
constructed as the reduced closed subgroup scheme `Spec (A ⧸ vanishingIdeal k A Γ)`. -/
noncomputable def zariskiClosure (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (vanishingIdeal k A Γ)

/-- The Zariski closure of a subgroup `Γ ≤ G(k)` (given directly as a subgroup of `kPoints`). -/
noncomputable def zariskiClosurePoints
    (Γ : Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  zariskiClosure k A (Γ.comap (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)

/-- `zariskiClosure k A Γ` is always reduced. -/
instance isReduced_zariskiClosure (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    IsReduced (zariskiClosure k A Γ).carrier.left := by
  change IsReduced (Spec ↧(A ⧸ vanishingIdeal k A Γ))
  infer_instance

/-- Over an algebraically closed field `k` with finitely generated `A`, `zariskiClosure k A Γ`
is smooth. -/
instance smooth_zariskiClosure [IsAlgClosed k] [Algebra.FiniteType k A]
    (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    Smooth (zariskiClosure k A Γ).carrier.hom :=
  isSmooth_spec_of_isReduced_of_isAlgClosed (k := k) (A := A ⧸ vanishingIdeal k A Γ)

/-- Every element of `Γ` lies in `(zariskiClosure k A Γ)(k)`. -/
lemma mem_zariskiClosure_pointsSubgroup (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Γ) :
    affinePointsEquiv g ∈ (zariskiClosure k A Γ).pointsSubgroup (baseSpec k) := by
  rw [zariskiClosure, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
  intro a ha
  change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0
  rw [MulEquiv.symm_apply_apply]
  exact ha g hg

/-- Universal property of `zariskiClosure`: for any Hopf ideal `J`, `zariskiClosure k A Γ ≤
ofHopfIdeal k A J` if and only if every `g ∈ Γ` lies in `(ofHopfIdeal k A J)(k)`. -/
theorem zariskiClosure_le_ofHopfIdeal_iff (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    (J : Ideal A) [J.IsHopfIdeal k] :
    zariskiClosure k A Γ ≤ ClosedSubgroupScheme.ofHopfIdeal k A J ↔
      ∀ g ∈ Γ, affinePointsEquiv g ∈
        (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k) := by
  rw [zariskiClosure, ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff]
  constructor
  · intro hJ g hg
    rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
    intro a ha
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0
    rw [MulEquiv.symm_apply_apply]
    exact hJ ha g hg
  · intro h a ha g hg
    have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff J _).mp (h g hg) a ha
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0 at h1
    rw [MulEquiv.symm_apply_apply] at h1
    exact h1

/-- Over an algebraically closed field `k`, for finitely generated `A` and any Hopf ideal `I`, the
radical `I.radical` equals the vanishing ideal of `(ofHopfIdeal k A I)(k)`, and is therefore a
Hopf ideal. -/
lemma radical_eq_vanishingIdeal [IsAlgClosed k] [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k] :
    I.radical = vanishingIdeal k A
      (((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)).comap
        (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom) := by
  ext a
  constructor
  · rintro ⟨n, hn⟩ g hg
    have hkill : ∀ b ∈ I, g.ofConv b = 0 := by
      have hmem := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff I _).mp hg
      intro b hb
      have := hmem b hb
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) b = 0 at this
      rwa [MulEquiv.symm_apply_apply] at this
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hkill _ hn)
  · intro ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I a) := by
      apply isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ I)
      intro φ
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I))
      have hg : affinePointsEquiv g ∈
          (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) := by
        rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
        intro b hb
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) b = 0
        rw [MulEquiv.symm_apply_apply]
        change φ (Ideal.Quotient.mk I b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
      exact ha g hg
    obtain ⟨n, hn⟩ := hnil
    exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_pow])⟩

/-- Over an algebraically closed field `k`, the radical of any Hopf ideal in a finitely generated
commutative Hopf algebra `A` is a Hopf ideal. -/
instance isHopfIdeal_radical [IsAlgClosed k] [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k] : I.radical.IsHopfIdeal k := by
  rw [radical_eq_vanishingIdeal k A I]
  infer_instance

/-- The reduced closed subgroup scheme `H_red` associated to any closed subgroup scheme `H` of
`Spec A` over a field `k`, defined as the Zariski closure of `H(k)`. -/
noncomputable def reducedSubgroup
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  zariskiClosurePoints k A (H.pointsSubgroup (baseSpec k))

/-- `H_red` is smooth when `k = k̄` and `A` is finitely generated. -/
instance smooth_reducedSubgroup [IsAlgClosed k] [Algebra.FiniteType k A]
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    Smooth (reducedSubgroup k A H).carrier.hom :=
  smooth_zariskiClosure k A _

/-- `H_red ≤ H`. -/
lemma reducedSubgroup_le (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    reducedSubgroup k A H ≤ H := by
  obtain ⟨I, _, hHI, hIH⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv H
  refine le_trans ?_ hIH
  rw [reducedSubgroup, zariskiClosurePoints, zariskiClosure_le_ofHopfIdeal_iff]
  intro g hg
  exact ClosedSubgroupScheme.pointsSubgroup_mono hHI (baseSpec k) hg

/-- `H_red` has the exact same `k`-points as `H`. -/
lemma reducedSubgroup_pointsSubgroup (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    (reducedSubgroup k A H).pointsSubgroup (baseSpec k) = H.pointsSubgroup (baseSpec k) := by
  apply le_antisymm
  · exact ClosedSubgroupScheme.pointsSubgroup_mono (reducedSubgroup_le k A H) (baseSpec k)
  · intro x hx
    let g := (affinePointsEquiv (R := k) (A := A) (T := k)).symm x
    have hg : g ∈ (H.pointsSubgroup (baseSpec k)).comap
        (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom := by
      simpa [g] using hx
    have hmem := mem_zariskiClosure_pointsSubgroup k A _ hg
    simpa [g, reducedSubgroup, zariskiClosurePoints] using hmem

end ZariskiClosure

/-! ### 4. Fundamental theorem of coalgebras and linearization (`G ↪ GL_m`) -/

section FundamentalTheoremOfCoalgebras

variable (k A : Type*) [Field k] [CommRing A] [HopfAlgebra k A]

/-- The right regular comodule of `A` on itself, with coaction given by comultiplication `Δ`. -/
noncomputable def regularComodule : Comodule k A A where
  coact := Coalgebra.comul (R := k) (A := A)
  coassoc := Coalgebra.coassoc
  counit := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := A)) a
    simp only [LinearMap.comp_apply] at h
    rw [h]
    simp [TensorProduct.rid_tmul]

variable {k A}

/-- **Fundamental Theorem of Coalgebras (single element)**: in any right `A`-comodule `(V, ρ)`
over a field `k`, every element `v ∈ V` lies in a finite-dimensional subcomodule of `V`. -/
theorem Comodule.exists_fg_subcomodule_mem {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Comodule k A V) (v : V) :
    ∃ W : Comodule.Subcomodule ρ, Module.Finite k W.toSubmodule ∧ v ∈ W.toSubmodule := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  obtain ⟨s, hs⟩ := eq_sum_tensorBasisCoord b (ρ.coact v)
  let Wsub : Submodule k V :=
    Submodule.span k ((fun i => tensorBasisCoord b i (ρ.coact v)) '' (s : Set _))
  have hvW : v ∈ Wsub := by
    have hc := LinearMap.congr_fun ρ.counit v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    rw [← hc, hs, map_sum, map_sum]
    refine Submodule.sum_mem Wsub fun i hi => ?_
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact Submodule.smul_mem Wsub _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hcoactW : ∀ w ∈ Wsub, ρ.coact w ∈ LinearMap.range (Wsub.subtype.rTensor A) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨l, hl, rfl⟩
      let proj : V ⊗[k] (A ⊗[k] A) →ₗ[k] V ⊗[k] A :=
        (TensorProduct.rid k (V ⊗[k] A)).toLinearMap ∘ₗ
          ((b.coord l).lTensor (V ⊗[k] A)) ∘ₗ
          (TensorProduct.assoc k V A A).symm.toLinearMap
      have hco := congrArg proj (LinearMap.congr_fun ρ.coassoc v)
      have hLHS : proj ((TensorProduct.assoc k V A A) ((ρ.coact.rTensor A) (ρ.coact v))) =
          ρ.coact (tensorBasisCoord b l (ρ.coact v)) := by
        rw [hs, map_sum, map_sum, map_sum]
        conv_rhs => rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, tensorBasisCoord_tmul, map_smul]
      have hRHS : proj ((Coalgebra.comul (R := k) (A := A)).lTensor V (ρ.coact v)) ∈
          LinearMap.range (Wsub.subtype.rTensor A) := by
        rw [hs, map_sum, map_sum]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hmem_i : tensorBasisCoord b i (ρ.coact v) ∈ Wsub :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        have haux : ∀ (w : V), w ∈ Wsub → ∀ z : A ⊗[k] A,
            proj (w ⊗ₜ[k] z) ∈ LinearMap.range (Wsub.subtype.rTensor A) := by
          intro w hw z
          induction z using TensorProduct.inductionOn with
          | tmul a₁ a₂ =>
            have hval : proj (w ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂)) =
                (Wsub.subtype.rTensor A) (⟨w, hw⟩ ⊗ₜ[k] (b.coord l a₂ • a₁)) := by
              simp [proj, TensorProduct.rid_tmul, TensorProduct.tmul_smul]
            rw [hval]
            exact LinearMap.mem_range_self _ _
          | add z₁ z₂ hz₁ hz₂ =>
            rw [TensorProduct.tmul_add, map_add]
            exact Submodule.add_mem _ hz₁ hz₂
        simpa only [LinearMap.lTensor_tmul] using
          haux (tensorBasisCoord b i (ρ.coact v)) hmem_i (Coalgebra.comul (R := k) (b i))
      change proj ((TensorProduct.assoc k V A A) ((ρ.coact.rTensor A) (ρ.coact v))) =
        proj ((Coalgebra.comul (R := k) (A := A)).lTensor V (ρ.coact v)) at hco
      rw [hLHS] at hco
      rwa [hco]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  refine ⟨⟨Wsub, hcoactW⟩, ?_, hvW⟩
  exact Module.Finite.span_of_finite k (s.finite_toSet.image _)

/-- **Fundamental Theorem of Coalgebras (finite set)**: every finite subset `S` of a right
`A`-comodule `(V, ρ)` over a field `k` is contained in a finite-dimensional subcomodule. -/
theorem Comodule.exists_fg_subcomodule_containing {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Comodule k A V) (S : Finset V) :
    ∃ W : Comodule.Subcomodule ρ, Module.Finite k W.toSubmodule ∧ ∀ s ∈ S, s ∈ W.toSubmodule := by
  classical
  choose Wf hWfin hWmem using fun v : V => ρ.exists_fg_subcomodule_mem v
  let Wsub : Submodule k V := ⨆ s ∈ S, (Wf s).toSubmodule
  have hcoact : ∀ w ∈ Wsub, ρ.coact w ∈ LinearMap.range (Wsub.subtype.rTensor A) := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem i x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hi y hy =>
        obtain ⟨z, hz⟩ := (Wf i).coact_mem y hy
        have hle : (Wf i).toSubmodule ≤ Wsub :=
          le_iSup₂ (f := fun s (_ : s ∈ S) => (Wf s).toSubmodule) i hi
        refine ⟨(Submodule.inclusion hle).rTensor A z, ?_⟩
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        exact hz
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  have hfin : Module.Finite k Wsub := by
    have hfg : Wsub.FG := by
      rw [show Wsub = Finset.sup S (fun s => (Wf s).toSubmodule) by
        simp [Wsub, Finset.sup_eq_iSup]]
      refine Submodule.fg_finset_sup S (fun s => (Wf s).toSubmodule) fun s _ => ?_
      have : Module.Finite k (Wf s).toSubmodule := hWfin s
      exact Module.Finite.iff_fg.mp this
    exact Module.Finite.iff_fg.mpr hfg
  refine ⟨⟨Wsub, hcoact⟩, hfin, fun s hs => ?_⟩
  exact le_iSup₂ (f := fun s (_ : s ∈ S) => (Wf s).toSubmodule) s hs (hWmem s)

/-- Restrict a right `A`-comodule `ρ` to a subcomodule `W`. -/
noncomputable def Comodule.Subcomodule.toComodule {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Comodule k A V} (W : Comodule.Subcomodule ρ) : Comodule k A W.toSubmodule := by
  have hinj : Function.Injective (W.toSubmodule.subtype.rTensor A) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ W.toSubmodule.injective_subtype
  let coactW : W.toSubmodule →ₗ[k] W.toSubmodule ⊗[k] A :=
    { toFun := fun w => Classical.choose (W.coact_mem w.1 w.2)
      map_add' := fun x y => hinj (by
        rw [map_add, Classical.choose_spec (W.coact_mem (x + y).1 (x + y).2),
          Classical.choose_spec (W.coact_mem x.1 x.2),
          Classical.choose_spec (W.coact_mem y.1 y.2)]
        exact map_add ρ.coact x.1 y.1)
      map_smul' := fun c x => hinj (by
        rw [map_smul, Classical.choose_spec (W.coact_mem (c • x).1 (c • x).2),
          Classical.choose_spec (W.coact_mem x.1 x.2)]
        exact map_smul ρ.coact c x.1) }
  have hcoactW : ∀ w : W.toSubmodule,
      (W.toSubmodule.subtype.rTensor A) (coactW w) = ρ.coact w.1 :=
    fun w => Classical.choose_spec (W.coact_mem w.1 w.2)
  refine
    { coact := coactW
      coassoc := ?_
      counit := ?_ }
  · apply LinearMap.ext; intro w
    have hinj2 : Function.Injective (W.toSubmodule.subtype.rTensor (A ⊗[k] A)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ W.toSubmodule.injective_subtype
    apply hinj2
    have hL : (W.toSubmodule.subtype.rTensor (A ⊗[k] A))
        ((TensorProduct.assoc k W.toSubmodule A A) ((coactW.rTensor A) (coactW w))) =
        (TensorProduct.assoc k V A A) ((ρ.coact.rTensor A) (ρ.coact w.1)) := by
      have hcomm1 : (W.toSubmodule.subtype.rTensor (A ⊗[k] A)) ∘ₗ
            (TensorProduct.assoc k W.toSubmodule A A).toLinearMap =
          (TensorProduct.assoc k V A A).toLinearMap ∘ₗ
            ((W.toSubmodule.subtype.rTensor A).rTensor A) := by
        apply TensorProduct.ext'; intro x a₂
        induction x using TensorProduct.inductionOn with
        | tmul u a₁ => rfl
        | add x₁ x₂ hx₁ hx₂ =>
          rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]
      have hcomm2 : (W.toSubmodule.subtype.rTensor A) ∘ₗ coactW =
          ρ.coact ∘ₗ W.toSubmodule.subtype := by
        ext u; exact hcoactW u
      calc (W.toSubmodule.subtype.rTensor (A ⊗[k] A))
            ((TensorProduct.assoc k W.toSubmodule A A) ((coactW.rTensor A) (coactW w)))
          = (TensorProduct.assoc k V A A)
              (((W.toSubmodule.subtype.rTensor A).rTensor A) ((coactW.rTensor A) (coactW w))) :=
            LinearMap.congr_fun hcomm1 _
        _ = (TensorProduct.assoc k V A A)
              (((W.toSubmodule.subtype.rTensor A ∘ₗ coactW).rTensor A) (coactW w)) := by
            rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        _ = (TensorProduct.assoc k V A A)
              ((ρ.coact.rTensor A) ((W.toSubmodule.subtype.rTensor A) (coactW w))) := by
            rw [hcomm2, LinearMap.rTensor_comp, LinearMap.comp_apply]
        _ = (TensorProduct.assoc k V A A) ((ρ.coact.rTensor A) (ρ.coact w.1)) := by
            rw [hcoactW]
    have hR : (W.toSubmodule.subtype.rTensor (A ⊗[k] A))
        (((Coalgebra.comul (R := k) (A := A)).lTensor W.toSubmodule) (coactW w)) =
        ((Coalgebra.comul (R := k) (A := A)).lTensor V) (ρ.coact w.1) := by
      have hcomm : (W.toSubmodule.subtype.rTensor (A ⊗[k] A)) ∘ₗ
            (Coalgebra.comul (R := k) (A := A)).lTensor W.toSubmodule =
          (Coalgebra.comul (R := k) (A := A)).lTensor V ∘ₗ
            W.toSubmodule.subtype.rTensor A := by
        apply TensorProduct.ext'; intro u a; rfl
      rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hcoactW]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hL, hR]
    exact LinearMap.congr_fun ρ.coassoc w.1
  · apply LinearMap.ext; intro w
    apply Subtype.ext
    have hcomm : W.toSubmodule.subtype ∘ₗ (TensorProduct.rid k W.toSubmodule).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).lTensor W.toSubmodule =
        (TensorProduct.rid k V).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ
          W.toSubmodule.subtype.rTensor A := by
      apply TensorProduct.ext'; intro u a
      simp [TensorProduct.rid_tmul]
    calc (W.toSubmodule.subtype)
          (((TensorProduct.rid k W.toSubmodule).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := A)).lTensor W.toSubmodule ∘ₗ coactW) w)
        = ((TensorProduct.rid k V).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := A)).lTensor V)
            ((W.toSubmodule.subtype.rTensor A) (coactW w)) :=
          LinearMap.congr_fun hcomm (coactW w)
      _ = ((TensorProduct.rid k V).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ ρ.coact) w.1 := by
          rw [hcoactW]; rfl
      _ = w.1 := LinearMap.congr_fun ρ.counit w.1

lemma Comodule.Subcomodule.toComodule_coact {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Comodule k A V} (W : Comodule.Subcomodule ρ) (w : W.toSubmodule) :
    (W.toSubmodule.subtype.rTensor A) (W.toComodule.coact w) = ρ.coact w.1 :=
  Classical.choose_spec (W.coact_mem w.1 w.2)

end FundamentalTheoremOfCoalgebras

section Linearization

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Given a finite-dimensional right `A`-comodule `(V, ρ)` and a basis `b : Module.Basis n k V`,
the matrix coefficients `c_{i,j} ∈ A` defined by `ρ(b j) = ∑ i, b i ⊗ c_{i,j}`. -/
noncomputable def Comodule.matrixCoeff {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) (i j : n) : A :=
  (TensorProduct.lid k A).toLinearMap (((b.coord i).rTensor A) (ρ.coact (b j)))

/-- Expansion `ρ(b j) = ∑ i, b i ⊗ matrixCoeff ρ b i j`. -/
lemma Comodule.coact_basis {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) (j : n) :
    ρ.coact (b j) = ∑ i : n, b i ⊗ₜ[k] ρ.matrixCoeff b i j := by
  have hexp : ∀ z : V ⊗[k] A,
      z = ∑ i : n, b i ⊗ₜ[k] ((TensorProduct.lid k A).toLinearMap (((b.coord i).rTensor A) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v a =>
      conv_lhs => rw [← b.sum_repr v]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [TensorProduct.smul_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_add, TensorProduct.tmul_add]
  exact hexp (ρ.coact (b j))

/-- Comultiplication on matrix coefficients: `Δ(c_{i,j}) = ∑ l, c_{i,l} ⊗ c_{l,j}`. -/
lemma Comodule.comul_matrixCoeff {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) (i j : n) :
    Coalgebra.comul (R := k) (ρ.matrixCoeff b i j) =
      ∑ l : n, ρ.matrixCoeff b i l ⊗ₜ[k] ρ.matrixCoeff b l j := by
  let proj : V ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
    (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ (b.coord i).rTensor (A ⊗[k] A)
  have hproj_tmul : ∀ (l : n) (z : A ⊗[k] A),
      proj (b l ⊗ₜ[k] z) = if l = i then z else 0 := by
    intro l z
    simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, TensorProduct.lid_tmul]
    by_cases h : l = i
    · subst h; simp
    · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]
  have hco := congrArg proj (LinearMap.congr_fun ρ.coassoc (b j))
  have hRHS : proj ((Coalgebra.comul (R := k) (A := A)).lTensor V (ρ.coact (b j))) =
      Coalgebra.comul (R := k) (ρ.matrixCoeff b i j) := by
    rw [ρ.coact_basis b j, map_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · simp [hproj_tmul]
    · intro l _ hli; simp [hproj_tmul, hli]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hLHS : proj ((TensorProduct.assoc k V A A) ((ρ.coact.rTensor A) (ρ.coact (b j)))) =
      ∑ l : n, ρ.matrixCoeff b i l ⊗ₜ[k] ρ.matrixCoeff b l j := by
    rw [ρ.coact_basis b j, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [LinearMap.rTensor_tmul, ρ.coact_basis b l, TensorProduct.sum_tmul, map_sum]
    rw [Finset.sum_eq_single i]
    · simp [TensorProduct.assoc_tmul, hproj_tmul]
    · intro r _ hri; simp [TensorProduct.assoc_tmul, hproj_tmul, hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change proj ((TensorProduct.assoc k V A A) ((ρ.coact.rTensor A) (ρ.coact (b j)))) =
    proj ((Coalgebra.comul (R := k) (A := A)).lTensor V (ρ.coact (b j))) at hco
  rw [hLHS, hRHS] at hco
  exact hco.symm

/-- Counit on matrix coefficients: `ε(c_{i,j}) = δ_{i,j}`. -/
lemma Comodule.counit_matrixCoeff {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) (i j : n) :
    Coalgebra.counit (R := k) (ρ.matrixCoeff b i j) = if i = j then 1 else 0 := by
  have hc := congrArg (b.coord i) (LinearMap.congr_fun ρ.counit (b j))
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ρ.coact_basis b j, map_sum,
    LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul] at hc
  rw [Finset.sum_eq_single i] at hc
  · simp only [Finsupp.single_eq_same, mul_one] at hc
    rw [hc, Finsupp.single_apply]
  · intro l _ hli
    simp [Finsupp.single_eq_of_ne (Ne.symm hli)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The determinant of the matrix of coefficients `(c_{i,j})` is a unit in `A`. -/
lemma Comodule.isUnit_det_matrixCoeff {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) :
    IsUnit (Matrix.of fun i j => ρ.matrixCoeff b i j).det := by
  let C : Matrix n n A := Matrix.of fun i j => ρ.matrixCoeff b i j
  let S : Matrix n n A := Matrix.of fun i j => HopfAlgebra.antipode k (ρ.matrixCoeff b i j)
  have hSC : S * C = 1 := by
    ext i j
    simp only [Matrix.mul_apply, S, C, Matrix.of_apply, Matrix.one_apply]
    have hant := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.antipode_mul_id (R := k) (C := A)))
      (ρ.matrixCoeff b i j)
    change (LinearMap.mul' k A)
      ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
        (Coalgebra.comul (R := k) (ρ.matrixCoeff b i j))) =
      algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff b i j)) at hant
    rw [ρ.comul_matrixCoeff b i j, ρ.counit_matrixCoeff b i j, map_sum, map_sum] at hant
    simpa [LinearMap.mul'_apply] using hant
  refine IsUnit.of_mul_eq_one S.det ?_
  rw [mul_comm, ← Matrix.det_mul, hSC, Matrix.det_one]

/-- The bialgebra homomorphism `GLHopf k n →ₐc[k] A` attached to a finite-dimensional comodule
`(V, ρ)` with basis `b : Module.Basis n k V`. -/
noncomputable def Comodule.glBialgHom {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) :
    GLHopf k n →ₐc[k] A := by
  let φ₀ : MatBialg k n →ₐ[k] A :=
    MvPolynomial.aeval fun p : n × n => ρ.matrixCoeff b p.1 p.2
  have hdet : φ₀ (detPoly k n) = (Matrix.of fun i j => ρ.matrixCoeff b i j).det := by
    calc φ₀ (detPoly k n)
        = (φ₀.toRingHom.mapMatrix (genericMatrix k n)).det := RingHom.map_det φ₀.toRingHom _
      _ = (Matrix.of fun i j => ρ.matrixCoeff b i j).det := by
          congr 1; ext i j; simp [genericMatrix, φ₀]
  let φ : GLHopf k n →ₐ[k] A := glLift k n φ₀ (hdet ▸ ρ.isUnit_det_matrixCoeff b)
  have hφX : ∀ i j : n, φ (glX k n i j) = ρ.matrixCoeff b i j := fun i j => by
    simp [φ, glX, φ₀]
  exact
    { __ := φ
      map_smul' := fun r x => map_smul φ r x
      counit_comp := by
        have h : (Bialgebra.counitAlgHom k A).comp φ = Bialgebra.counitAlgHom k (GLHopf k n) := by
          apply glHopf_algHom_ext k n
          intro i j
          simp only [AlgHom.comp_apply, hφX]
          change Coalgebra.counit (R := k) (ρ.matrixCoeff b i j) = glCounit k n (glX k n i j)
          rw [ρ.counit_matrixCoeff, glCounit_glX]
        exact congrArg AlgHom.toLinearMap h
      map_comp_comul := by
        have h : (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom k (GLHopf k n)) =
            (Bialgebra.comulAlgHom k A).comp φ := by
          apply glHopf_algHom_ext k n
          intro i j
          simp only [AlgHom.comp_apply]
          change Algebra.TensorProduct.map φ φ (glComul k n (glX k n i j)) =
            Coalgebra.comul (R := k) (φ (glX k n i j))
          rw [glComul_glX, hφX, map_sum, ρ.comul_matrixCoeff]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Algebra.TensorProduct.map_tmul, hφX, hφX]
        exact congrArg AlgHom.toLinearMap h }

@[simp]
lemma Comodule.glBialgHom_glX {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) (i j : n) :
    ρ.glBialgHom b (glX k n i j) = ρ.matrixCoeff b i j := by
  simp [glBialgHom, glX]

/-- The group scheme homomorphism `Spec A ⟶ GL_n` attached to a finite-dimensional comodule
`(V, ρ)` with basis `b : Module.Basis n k V`. -/
noncomputable def Comodule.glRepHom {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) :
    (Spec ↧A).asOver (Spec ↧k) ⟶ GLScheme k n :=
  ofBialgHom (ρ.glBialgHom b)

instance Comodule.isMonHom_glRepHom {V : Type*} [AddCommGroup V] [Module k V]
    {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Comodule k A V) (b : Module.Basis n k V) :
    IsMonHom (ρ.glRepHom b) :=
  isMonHom_ofBialgHom _

/-- **Linearization Theorem (affine Hopf algebra form)**: every finitely generated commutative
Hopf algebra `A` over a field `k` is a quotient of `GLHopf k (Fin m)` for some `m : ℕ`, giving a
closed immersion of group schemes `Spec A ↪ GL_m`. -/
theorem exists_closedImmersion_GLScheme [Algebra.FiniteType k A] :
    ∃ (m : ℕ) (φ : (Spec ↧A).asOver (Spec ↧k) ⟶ GLScheme k (Fin m)),
      IsMonHom φ ∧ IsClosedImmersion φ.left := by
  classical
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out (R := k) (A := A))
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  let m : ℕ := Module.finrank k W.toSubmodule
  let b : Module.Basis (Fin m) k W.toSubmodule := Module.finBasis k W.toSubmodule
  let f : GLHopf k (Fin m) →ₐc[k] A := W.toComodule.glBialgHom b
  have hsurj : Function.Surjective f := by
    have hrange : ∀ s ∈ S, s ∈ f.toAlgHom.range := by
      intro s hs
      have hWmem : ∀ w : W.toSubmodule, w.1 ∈ f.toAlgHom.range := by
        intro w
        have hbj : ∀ j : Fin m, (b j).1 ∈ f.toAlgHom.range := by
          intro j
          have hco := W.toComodule_coact (b j)
          rw [W.toComodule.coact_basis b j, map_sum] at hco
          have hlc := congrArg (TensorProduct.lid k A).toLinearMap
            (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) (b j).1)
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.lid_tmul, one_smul] at hlc
          have hco' : Coalgebra.comul (R := k) (b j).1 =
              ∑ i : Fin m, (b i).1 ⊗ₜ[k] W.toComodule.matrixCoeff b i j := by
            simpa [regularComodule] using hco.symm
          rw [hco', map_sum, map_sum] at hlc
          rw [← hlc]
          refine Subalgebra.sum_mem _ fun i _ => ?_
          simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
          refine Subalgebra.smul_mem _ ?_ _
          exact ⟨glX k (Fin m) i j, W.toComodule.glBialgHom_glX b i j⟩
        have hrepr : w = ∑ j : Fin m, b.repr w j • b j := (b.sum_repr w).symm
        have hw1 : w.1 = ∑ j : Fin m, b.repr w j • (b j).1 := by
          conv_lhs => rw [hrepr]
          rw [Submodule.coe_sum]
          rfl
        rw [hw1]
        exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbj j) _
      exact hWmem ⟨s, hSW s hs⟩
    have htop : f.toAlgHom.range = ⊤ := by
      rw [eq_top_iff, ← hS, Algebra.adjoin_le_iff]
      intro s hs
      exact hrange s hs
    intro a
    have ha : a ∈ f.toAlgHom.range := by rw [htop]; trivial
    exact ha
  exact ⟨m, ofBialgHom f, isMonHom_ofBialgHom f, isClosedImmersion_ofBialgHom_of_surjective f hsurj⟩

/-- **Linearization Theorem (general form)**: every linear algebraic group scheme `G` over a field
`k` admits a closed immersion of group schemes `G ↪ GL_m` for some `m : ℕ`. -/
theorem exists_closedImmersion_GLScheme_of_isLinearAlgebraicGroup
    (G : Over (Spec ↧k)) [GrpObj G] [IsLinearAlgebraicGroup G] :
    ∃ (m : ℕ) (φ : G ⟶ GLScheme k (Fin m)), IsMonHom φ ∧ IsClosedImmersion φ.left := by
  obtain ⟨A, _, _, e, he, _⟩ := exists_hopfAlgebra_iso (R := k) G
  have : Algebra.FiniteType k A := algebraFiniteType_of_iso_spec e
  obtain ⟨m, ψ, hψmon, hψci⟩ := exists_closedImmersion_GLScheme (k := k) (A := A)
  have : IsMonHom e.hom := he
  have : IsMonHom ψ := hψmon
  have : IsClosedImmersion ψ.left := hψci
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  refine ⟨m, e.hom ≫ ψ, inferInstance, ?_⟩
  rw [Over.comp_left]
  infer_instance

end Linearization


end LinearizationModule

section IdentityComponentModule
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
/-! ### 1. Translation, conjugation, and antipode automorphisms on the coordinate Hopf algebra -/

section Translations

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Right translation `R_g : A →ₐ[k] A` by a rational point `g ∈ WithConv (A →ₐ[k] k)`,
defined by `R_g(a) = (id ⊗ g)(Δ a)`.  On `k`-points, `h ∘ R_g = h * g`. -/
noncomputable def rightTransAlgHom (g : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
  (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g.ofConv)
    (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)

/-- Left translation `L_g : A →ₐ[k] A` by a rational point `g ∈ WithConv (A →ₐ[k] k)`,
defined by `L_g(a) = (g ⊗ id)(Δ a)`.  On `k`-points, `h ∘ L_g = g * h`. -/
noncomputable def leftTransAlgHom (g : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
  (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g.ofConv) (AlgHom.id k A)
    (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)

lemma rightTransAlgHom_toLinearMap (g : WithConv (A →ₐ[k] k)) :
    (rightTransAlgHom g).toLinearMap =
      (TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A ∘ₗ
        Coalgebra.comul (R := k) (A := A) := by
  have h1 : (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g.ofConv)
        (fun _ _ => Commute.all _ _)).toLinearMap =
      (TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A := by
    apply TensorProduct.ext'; intro a b
    simp [Algebra.smul_def, mul_comm, TensorProduct.rid_tmul]
  ext a
  exact LinearMap.congr_fun h1 (Coalgebra.comul (R := k) a)

lemma leftTransAlgHom_toLinearMap (g : WithConv (A →ₐ[k] k)) :
    (leftTransAlgHom g).toLinearMap =
      (TensorProduct.lid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.rTensor A ∘ₗ
        Coalgebra.comul (R := k) (A := A) := by
  have h1 : (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g.ofConv) (AlgHom.id k A)
        (fun _ _ => Commute.all _ _)).toLinearMap =
      (TensorProduct.lid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.rTensor A := by
    apply TensorProduct.ext'; intro a b
    simp [Algebra.smul_def, TensorProduct.lid_tmul]
  ext a
  exact LinearMap.congr_fun h1 (Coalgebra.comul (R := k) a)

lemma rightTransAlgHom_one : rightTransAlgHom (k := k) (A := A) 1 = AlgHom.id k A := by
  apply AlgHom.toLinearMap_injective
  rw [rightTransAlgHom_toLinearMap]
  exact (regularComodule k A).counit

lemma leftTransAlgHom_one : leftTransAlgHom (k := k) (A := A) 1 = AlgHom.id k A := by
  apply AlgHom.toLinearMap_injective
  rw [leftTransAlgHom_toLinearMap]
  ext a
  change (TensorProduct.lid k A)
    (((Coalgebra.counit (R := k) (A := A)).rTensor A) (Coalgebra.comul (R := k) a)) = a
  rw [← LinearMap.comp_apply, Coalgebra.rTensor_counit_comp_comul]
  simp [TensorProduct.lid_tmul]

lemma rightTransAlgHom_mul (g₁ g₂ : WithConv (A →ₐ[k] k)) :
    rightTransAlgHom (g₁ * g₂) = (rightTransAlgHom g₁).comp (rightTransAlgHom g₂) := by
  apply AlgHom.toLinearMap_injective
  have h := (regularComodule k A).toEndHom.map_mul g₁ g₂
  rw [AlgHom.comp_toLinearMap, rightTransAlgHom_toLinearMap, rightTransAlgHom_toLinearMap,
    rightTransAlgHom_toLinearMap]
  exact h

lemma leftTransAlgHom_mul (g₁ g₂ : WithConv (A →ₐ[k] k)) :
    leftTransAlgHom (g₁ * g₂) = (leftTransAlgHom g₂).comp (leftTransAlgHom g₁) := by
  apply AlgHom.toLinearMap_injective
  ext a
  have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A)) a
  let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    (TensorProduct.lid k A).toLinearMap ∘ₗ
      TensorProduct.map g₁.ofConv.toLinearMap
        ((TensorProduct.lid k A).toLinearMap ∘ₗ
          TensorProduct.map g₂.ofConv.toLinearMap LinearMap.id)
  have hF := congrArg F hco
  have hR : F ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a)) =
      leftTransAlgHom g₂ (leftTransAlgHom g₁ a) := by
    have hcomp : F ∘ₗ (Coalgebra.comul (R := k) (A := A)).lTensor A =
        (leftTransAlgHom g₂).toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
          g₁.ofConv.toLinearMap.rTensor A := by
      apply TensorProduct.ext'; intro x y
      simp only [F, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
        AlgHom.toLinearMap_apply]
      congr 1
      exact (LinearMap.congr_fun (leftTransAlgHom_toLinearMap g₂) y).symm
    have hstep := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
    exact hstep.trans (congrArg (leftTransAlgHom g₂)
      (LinearMap.congr_fun (leftTransAlgHom_toLinearMap g₁) a).symm)
  have hL : F ((TensorProduct.assoc k A A A)
        (((Coalgebra.comul (R := k) (A := A)).rTensor A) (Coalgebra.comul (R := k) a))) =
      leftTransAlgHom (g₁ * g₂) a := by
    have hcomp : F ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
          (Coalgebra.comul (R := k) (A := A)).rTensor A =
        (TensorProduct.lid k A).toLinearMap ∘ₗ (g₁ * g₂).ofConv.toLinearMap.rTensor A := by
      apply TensorProduct.ext'; intro x y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, AlgHom.toLinearMap_apply]
      have hconv : (g₁ * g₂).ofConv x =
          (Algebra.TensorProduct.lmul' k)
            (Algebra.TensorProduct.map g₁.ofConv g₂.ofConv (Coalgebra.comul (R := k) x)) := rfl
      rw [hconv]
      generalize Coalgebra.comul (R := k) x = z
      induction z using TensorProduct.inductionOn with
      | tmul x₁ x₂ =>
        simp only [F, LinearMap.comp_apply, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_smul]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, add_smul, hz₁, hz₂]
    have hstep := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
    exact hstep.trans (LinearMap.congr_fun (leftTransAlgHom_toLinearMap (g₁ * g₂)) a).symm
  change F ((TensorProduct.assoc k A A A)
      (((Coalgebra.comul (R := k) (A := A)).rTensor A) (Coalgebra.comul (R := k) a))) =
    F ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a)) at hF
  rw [hL, hR] at hF
  exact hF

lemma comp_rightTransAlgHom (h g : WithConv (A →ₐ[k] k)) :
    h.ofConv.comp (rightTransAlgHom g) = (h * g).ofConv := by
  ext a
  have h2 : (h.ofConv.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap) ∘ₗ
        g.ofConv.toLinearMap.lTensor A =
      (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map h.ofConv.toLinearMap g.ofConv.toLinearMap := by
    apply TensorProduct.ext'; intro a₁ a₂
    simp [TensorProduct.rid_tmul, map_smul, smul_eq_mul, mul_comm]
  have h1 : (h.ofConv.comp (rightTransAlgHom g)).toLinearMap =
      ((Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map h.ofConv.toLinearMap g.ofConv.toLinearMap) ∘ₗ
        Coalgebra.comul (R := k) (A := A) := by
    rw [AlgHom.comp_toLinearMap, rightTransAlgHom_toLinearMap,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h2]
  exact LinearMap.congr_fun h1 a

lemma comp_leftTransAlgHom (h g : WithConv (A →ₐ[k] k)) :
    h.ofConv.comp (leftTransAlgHom g) = (g * h).ofConv := by
  ext a
  have h2 : (h.ofConv.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap) ∘ₗ
        g.ofConv.toLinearMap.rTensor A =
      (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map g.ofConv.toLinearMap h.ofConv.toLinearMap := by
    apply TensorProduct.ext'; intro a₁ a₂
    simp [TensorProduct.lid_tmul, map_smul, smul_eq_mul]
  have h1 : (h.ofConv.comp (leftTransAlgHom g)).toLinearMap =
      ((Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map g.ofConv.toLinearMap h.ofConv.toLinearMap) ∘ₗ
        Coalgebra.comul (R := k) (A := A) := by
    rw [AlgHom.comp_toLinearMap, leftTransAlgHom_toLinearMap,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h2]
  exact LinearMap.congr_fun h1 a

/-- Right translation `R_g` as a `k`-algebra automorphism `A ≃ₐ[k] A`. -/
noncomputable def rightTransAlgEquiv (g : WithConv (A →ₐ[k] k)) : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (rightTransAlgHom g) (rightTransAlgHom g⁻¹)
    (by rw [← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one])
    (by rw [← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one])

/-- Left translation `L_g` as a `k`-algebra automorphism `A ≃ₐ[k] A`. -/
noncomputable def leftTransAlgEquiv (g : WithConv (A →ₐ[k] k)) : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (leftTransAlgHom g) (leftTransAlgHom g⁻¹)
    (by rw [← leftTransAlgHom_mul, inv_mul_cancel, leftTransAlgHom_one])
    (by rw [← leftTransAlgHom_mul, mul_inv_cancel, leftTransAlgHom_one])

/-- Conjugation `conj_g : A ≃ₐ[k] A` satisfying `h ∘ conj_g = g * h * g⁻¹` on `k`-points. -/
noncomputable def conjAlgEquiv (g : WithConv (A →ₐ[k] k)) : A ≃ₐ[k] A :=
  (rightTransAlgEquiv g⁻¹).trans (leftTransAlgEquiv g)

lemma comp_conjAlgEquiv (h g : WithConv (A →ₐ[k] k)) :
    h.ofConv.comp (conjAlgEquiv g).toAlgHom = (g * h * g⁻¹).ofConv := by
  change (h.ofConv.comp (leftTransAlgHom g)).comp (rightTransAlgHom g⁻¹) = _
  rw [comp_leftTransAlgHom, comp_rightTransAlgHom]

lemma comp_conjAlgEquiv_symm (h g : WithConv (A →ₐ[k] k)) :
    h.ofConv.comp (conjAlgEquiv g).symm.toAlgHom = (g⁻¹ * h * g).ofConv := by
  have hsymm : (conjAlgEquiv g).symm.toAlgHom =
      (rightTransAlgHom g).comp (leftTransAlgHom g⁻¹) := by
    ext a
    change rightTransAlgHom g⁻¹⁻¹ (leftTransAlgHom g⁻¹ a) = rightTransAlgHom g (leftTransAlgHom g⁻¹ a)
    rw [inv_inv]
  rw [hsymm, ← AlgHom.comp_assoc, comp_rightTransAlgHom, comp_leftTransAlgHom, mul_assoc]

lemma counit_comp_conjAlgEquiv (g : WithConv (A →ₐ[k] k)) :
    (Bialgebra.counitAlgHom k A).comp (conjAlgEquiv g).toAlgHom = Bialgebra.counitAlgHom k A := by
  have h := comp_conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) g
  rw [mul_one, mul_inv_cancel] at h
  exact h

/-- For a commutative Hopf algebra `A`, `S ∘ S = id`. -/
lemma antipodeAlgHom_comp_antipodeAlgHom :
    (HopfAlgebra.antipodeAlgHom k A).comp (HopfAlgebra.antipodeAlgHom k A) = AlgHom.id k A := by
  let e : WithConv (A →ₐ[k] A) := WithConv.toConv (AlgHom.id k A)
  have h := inv_inv e
  exact congrArg WithConv.ofConv h

/-- Antipode as a `k`-algebra automorphism `A ≃ₐ[k] A` (involutive for commutative Hopf algebras). -/
noncomputable def antipodeAlgEquiv : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (HopfAlgebra.antipodeAlgHom k A) (HopfAlgebra.antipodeAlgHom k A)
    (antipodeAlgHom_comp_antipodeAlgHom (k := k) (A := A))
    (antipodeAlgHom_comp_antipodeAlgHom (k := k) (A := A))

end Translations

/-! ### 2. Zariski's Lemma and normality detection on `k`-points -/

section ZariskiAndNormality

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Zariski's Lemma over an algebraically closed field `k`**: every maximal ideal of a finitely
generated `k`-algebra `A` is the kernel of a `k`-algebra homomorphism `A →ₐ[k] k`. -/
theorem exists_algHom_ker_eq_of_isMaximal {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∃ φ : A →ₐ[k] k, RingHom.ker φ.toRingHom = m := by
  let s : Spec ↧A ⟶ Spec ↧k := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType s := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap (A := k) (B := A)).mpr inferInstance
  let x : PrimeSpectrum A := ⟨m, inferInstance⟩
  have hx : IsClosed ({x} : Set (Spec ↧A)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr inferInstance
  let p : Spec ↧k ⟶ Spec ↧A := pointOfClosedPoint s x hx
  have hps : p ≫ s = 𝟙 (Spec ↧k) := pointOfClosedPoint_comp s x hx
  have hpx : p (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply s x hx _
  let ψ : CommRingCat.of A ⟶ CommRingCat.of k := Spec.preimage p
  have hψp : Spec.map ψ = p := Spec.map_preimage p
  have hψk : CommRingCat.ofHom (algebraMap k A) ≫ ψ = 𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψp, Spec.map_id]
    exact hps
  let φ : A →ₐ[k] k :=
    { toRingHom := ψ.hom
      commutes' := fun c => congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom c) hψk }
  refine ⟨φ, ?_⟩
  have hker : RingHom.ker φ.toRingHom = (Spec.map ψ (IsLocalRing.closedPoint k)).asIdeal := by
    ext a
    change φ a = 0 ↔ ψ.hom a ∈ (IsLocalRing.closedPoint k).asIdeal
    rw [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint k).asIdeal]
    simp [φ]
  rw [hker, hψp, hpx]

/-- Over an algebraically closed field `k`, for a reduced finitely generated `k`-Hopf algebra `A`
and a reduced closed subgroup scheme `H = ofHopfIdeal k A I`, scheme-theoretic normality
`H.IsNormal` is equivalent to normality of the group of `k`-points `H(k) ≤ G(k)`. -/
theorem ClosedSubgroupScheme.isNormal_ofHopfIdeal_iff_kPoints {A : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).IsNormal ↔
      ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)).Normal := by
  let G := (Spec ↧A).asOver (Spec ↧k)
  let H := ClosedSubgroupScheme.ofHopfIdeal k A I
  constructor
  · intro _; exact inferInstance
  · intro hnorm
    let conjUniv : G ⊗ H.carrier ⟶ G :=
      fst G H.carrier * (snd G H.carrier ≫ H.incl) * (fst G H.carrier)⁻¹
    have hredProd : IsReduced (G ⊗ H.carrier).left := by
      have : _root_.IsReduced (A ⊗[k] (A ⧸ I)) :=
        isReduced_tensorProduct_of_isAlgClosed (k := k) (A := A) (B := A ⧸ I)
      have e : (G ⊗ H.carrier).left ≅ Spec ↧(A ⊗[k] (A ⧸ I)) :=
        pullbackSpecIso k A (A ⧸ I)
      exact isReduced_of_isOpenImmersion e.hom
    have hLFTProd : LocallyOfFiniteType (G ⊗ H.carrier).hom := by
      have hG : LocallyOfFiniteType G.hom := by
        change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
        exact (RingHom.finiteType_algebraMap (A := k) (B := A)).mpr inferInstance
      have hH : LocallyOfFiniteType H.carrier.hom := inferInstance
      change LocallyOfFiniteType (pullback.fst G.hom H.carrier.hom ≫ G.hom)
      infer_instance
    have hkillUniv : ∀ a ∈ I,
        ClosedSubgroupScheme.sectionsPullback (A := ↧A) (ClosedSubgroupScheme.affineLeft conjUniv) a = 0 := by
      intro a ha
      refine ClosedSubgroupScheme.sectionsPullback_eq_zero_of_forall_points
        (X := (G ⊗ H.carrier).left) (s := (G ⊗ H.carrier).hom)
        (u := ClosedSubgroupScheme.affineLeft conjUniv) (Over.w conjUniv) a ?_
      intro p hp
      have hp' : p ≫ (G ⊗ H.carrier).hom = (baseSpec k).hom := by
        rw [hp]; exact (Spec.map_id _).symm
      let q : baseSpec k ⟶ G ⊗ H.carrier := Over.homMk p hp'
      let g₀ : Points G (baseSpec k) := q ≫ fst G H.carrier
      let h₀ : Points H.carrier (baseSpec k) := q ≫ snd G H.carrier
      have hconj_mem : q ≫ conjUniv ∈ H.pointsSubgroup (baseSpec k) := by
        have hcomp : q ≫ conjUniv = g₀ * (h₀ ≫ H.incl) * g₀⁻¹ := by
          dsimp [conjUniv]
          rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
        rw [hcomp]
        exact hnorm.conj_mem (h₀ ≫ H.incl) ⟨h₀, rfl⟩ g₀
      exact (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff I _).mp hconj_mem a ha
    refine ⟨fun T => ⟨fun x hx g => ?_⟩⟩
    obtain ⟨h, rfl⟩ := hx
    rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff]
    intro a ha
    have hfact : g * (H.pointsHom T h) * g⁻¹ = lift g h ≫ conjUniv := by
      dsimp [conjUniv, ClosedSubgroupScheme.pointsHom]
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, lift_fst,
        ← Category.assoc, lift_snd]
    rw [hfact]
    have hpb : ClosedSubgroupScheme.sectionsPullback (A := ↧A)
        (ClosedSubgroupScheme.affineLeft (lift g h ≫ conjUniv)) =
        ClosedSubgroupScheme.sectionsPullback (A := ↧A)
          (ClosedSubgroupScheme.affineLeft conjUniv) ≫ (lift g h).left.appTop := by
      have hcomp : ClosedSubgroupScheme.affineLeft (lift g h ≫ conjUniv) =
          (lift g h).left ≫ ClosedSubgroupScheme.affineLeft conjUniv := rfl
      rw [hcomp, ClosedSubgroupScheme.sectionsPullback, ClosedSubgroupScheme.sectionsPullback,
        Scheme.Hom.comp_appTop, Category.assoc]
    rw [hpb, CommRingCat.comp_apply, hkillUniv a ha, map_zero]

end ZariskiAndNormality

/-! ### 3. Minimal primes and homogeneity of reduced finite-type Hopf algebras -/

section Homogeneity

/-- Given a ring equivalence `e : A ≃+* A`, `Ideal.comap e.toRingHom` preserves minimal primes. -/
lemma comap_mem_minimalPrimes_iff {A : Type*} [CommRing A] (e : A ≃+* A) (p : Ideal A) :
    Ideal.comap e.toRingHom p ∈ minimalPrimes A ↔ p ∈ minimalPrimes A := by
  have h1 : ∀ (f : A ≃+* A) (q : Ideal A), q ∈ minimalPrimes A →
      Ideal.comap f.toRingHom q ∈ minimalPrimes A := by
    intro f q hq
    have : q.IsPrime := hq.1.1
    refine ⟨⟨inferInstance, bot_le⟩, fun r hr hrle => ?_⟩
    have : r.IsPrime := hr.1
    have hmap : Ideal.comap f.symm.toRingHom r ≤ q := by
      intro x hx
      have hx' : f.symm x ∈ r := hx
      have hfx : f (f.symm x) ∈ q := hrle hx'
      simpa using hfx
    have hqle : q ≤ Ideal.comap f.symm.toRingHom r :=
      hq.2 ⟨Ideal.comap_isPrime r f.symm.toRingHom, bot_le⟩ hmap
    intro x hx
    have hfx : f.symm (f x) ∈ r := hqle hx
    simpa using hfx
  constructor
  · intro h
    have hback := h1 e.symm _ h
    have heq : Ideal.comap e.symm.toRingHom (Ideal.comap e.toRingHom p) = p := by
      ext x
      change e (e.symm x) ∈ p ↔ x ∈ p
      simp
    rwa [heq] at hback
  · exact h1 e p

/-- For any minimal prime `p` of a finitely generated `k`-algebra `A` over `k = k̄`, there exists
a `k`-point `h₀` whose kernel contains `p` and NO other minimal prime of `A`. -/
lemma exists_algHom_unique_minimalPrime {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    ∃ h₀ : A →ₐ[k] k,
      p ≤ RingHom.ker h₀.toRingHom ∧
      ∀ q ∈ minimalPrimes A, q ≤ RingHom.ker h₀.toRingHom → q = p := by
  classical
  have : p.IsPrime := hp.1.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let others : Finset (Ideal A) := hfin.toFinset.erase p
  have hex : ∀ q ∈ others, ∃ x : A, x ∈ q ∧ x ∉ p := by
    intro q hq
    have hqmin : q ∈ minimalPrimes A := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hq)
    have hqne : q ≠ p := Finset.ne_of_mem_erase hq
    by_contra h
    push Not at h
    exact hqne (le_antisymm h (hp.2 hqmin.1 h))
  choose f hf using hex
  let g : A := ∏ q ∈ others.attach, f q.1 q.2
  have hg_not_p : g ∉ p := by
    intro hgp
    have : ∃ q ∈ others.attach, f q.1 q.2 ∈ p :=
      (Ideal.IsPrime.prod_mem_iff (p := p)).mp hgp
    obtain ⟨⟨q, hq⟩, _, hfp⟩ := this
    exact (hf q hq).2 hfp
  have hg_in : ∀ q ∈ others, g ∈ q := by
    intro q hq
    have hmem : (⟨q, hq⟩ : {x // x ∈ others}) ∈ others.attach := Finset.mem_attach _ _
    have hdvd : f q hq ∣ g := Finset.dvd_prod_of_mem (fun x : {x // x ∈ others} => f x.1 x.2) hmem
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact Ideal.mul_mem_right c q (hf q hq).1
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have hmk_ne : Ideal.Quotient.mk p g ≠ 0 := fun h0 => hg_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A ⧸ p) hmk_ne
  let h₀ : A →ₐ[k] k := φ.comp (Ideal.Quotient.mkₐ k p)
  refine ⟨h₀, ?_, ?_⟩
  · intro x hx
    change φ (Ideal.Quotient.mk p x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · intro q hq hqker
    by_contra hne
    have hqoth : q ∈ others := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hq⟩
    have hgq : g ∈ q := hg_in q hqoth
    exact hφ (hqker hgq)

variable (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **Homogeneity Theorem**: for EVERY `k`-point `h` of a finite-type Hopf algebra `Spec A` over
`k = k̄`, there is a UNIQUE minimal prime of `A` contained in `ker h`. -/
theorem existsUnique_minimalPrime_le_ker (h : WithConv (A →ₐ[k] k)) :
    ∃! p : Ideal A, p ∈ minimalPrimes A ∧ p ≤ RingHom.ker h.ofConv.toRingHom := by
  have : (RingHom.ker h.ofConv.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k A c, h.ofConv.commutes c⟩)
  have : (RingHom.ker h.ofConv.toRingHom).IsPrime := inferInstance
  obtain ⟨p, hp, hple⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A))
    (J := RingHom.ker h.ofConv.toRingHom) bot_le
  refine ⟨p, ⟨hp, hple⟩, ?_⟩
  obtain ⟨h₀', hp₀, huniq₀⟩ := exists_algHom_unique_minimalPrime (k := k) (A := A) p hp
  let h₀ : WithConv (A →ₐ[k] k) := WithConv.toConv h₀'
  let g : WithConv (A →ₐ[k] k) := h⁻¹ * h₀
  let e : A ≃+* A := (rightTransAlgEquiv g).toRingEquiv
  have hker_comap : Ideal.comap e.toRingHom (RingHom.ker h.ofConv.toRingHom) =
      RingHom.ker h₀.ofConv.toRingHom := by
    ext a
    change h.ofConv (rightTransAlgHom g a) = 0 ↔ h₀.ofConv a = 0
    have hcomp := AlgHom.congr_fun (comp_rightTransAlgHom h g) a
    simp only [AlgHom.comp_apply, g, mul_inv_cancel_left] at hcomp
    rw [hcomp]
  intro q ⟨hq, hqle⟩
  have h1 : Ideal.comap e.toRingHom p = p := by
    apply huniq₀ _ ((comap_mem_minimalPrimes_iff e p).mpr hp)
    rw [← hker_comap]
    exact Ideal.comap_mono hple
  have h2 : Ideal.comap e.toRingHom q = p := by
    apply huniq₀ _ ((comap_mem_minimalPrimes_iff e q).mpr hq)
    rw [← hker_comap]
    exact Ideal.comap_mono hqle
  have h3 : Ideal.comap e.toRingHom q = Ideal.comap e.toRingHom p := h2.trans h1.symm
  ext x
  have hmem : e (e.symm x) ∈ q ↔ e (e.symm x) ∈ p := SetLike.ext_iff.mp h3 (e.symm x)
  simpa using hmem

include k in
/-- Distinct minimal primes of `A` are comaximal (`p₁ ⊔ p₂ = ⊤`). -/
theorem minimalPrimes_pairwise_isCoprime {p₁ p₂ : Ideal A}
    (hp₁ : p₁ ∈ minimalPrimes A) (hp₂ : p₂ ∈ minimalPrimes A) (hne : p₁ ≠ p₂) :
    IsCoprime p₁ p₂ := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (p₁ ⊔ p₂) htop
  obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
  have hp₁le : p₁ ≤ RingHom.ker φ.toRingHom := hφ.symm ▸ le_trans le_sup_left hle
  have hp₂le : p₂ ≤ RingHom.ker φ.toRingHom := hφ.symm ▸ le_trans le_sup_right hle
  obtain ⟨p, _, huniq⟩ := existsUnique_minimalPrime_le_ker k A (WithConv.toConv φ)
  exact hne ((huniq p₁ ⟨hp₁, hp₁le⟩).trans (huniq p₂ ⟨hp₂, hp₂le⟩).symm)

/-- The defining prime Hopf ideal `p₀` of the reduced identity component `(G°)_red` of `G = Spec A`: the unique
minimal prime of `A` contained in the augmentation ideal `ker ε`. If `A` is reduced this is `G°`; for `G = μ_p` in
characteristic `p` it is the trivial group, although `G° = μ_p`. -/
noncomputable def identityComponentIdeal : Ideal A :=
  Classical.choose (existsUnique_minimalPrime_le_ker k A (1 : WithConv (A →ₐ[k] k)))

lemma identityComponentIdeal_mem_minimalPrimes :
    identityComponentIdeal k A ∈ minimalPrimes A :=
  (Classical.choose_spec (existsUnique_minimalPrime_le_ker k A
    (1 : WithConv (A →ₐ[k] k)))).1.1

instance identityComponentIdeal_isPrime : (identityComponentIdeal k A).IsPrime :=
  (identityComponentIdeal_mem_minimalPrimes k A).1.1

lemma identityComponentIdeal_le_ker_counit :
    identityComponentIdeal k A ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom :=
  (Classical.choose_spec (existsUnique_minimalPrime_le_ker k A
    (1 : WithConv (A →ₐ[k] k)))).1.2

lemma eq_identityComponentIdeal_of_mem_minimalPrimes {p : Ideal A}
    (hp : p ∈ minimalPrimes A) (hle : p ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom) :
    p = identityComponentIdeal k A :=
  (Classical.choose_spec (existsUnique_minimalPrime_le_ker k A
    (1 : WithConv (A →ₐ[k] k)))).2 p ⟨hp, hle⟩

/-- `identityComponentIdeal k A` is invariant under conjugation `conjAlgEquiv g` for every
`g ∈ G(k)`. -/
lemma comap_conjAlgEquiv_identityComponentIdeal (g : WithConv (A →ₐ[k] k)) :
    Ideal.comap (conjAlgEquiv g).toRingHom (identityComponentIdeal k A) =
      identityComponentIdeal k A := by
  apply eq_identityComponentIdeal_of_mem_minimalPrimes
  · exact (comap_mem_minimalPrimes_iff (conjAlgEquiv g).toRingEquiv _).mpr
      (identityComponentIdeal_mem_minimalPrimes k A)
  · intro x hx
    change Bialgebra.counitAlgHom k A x = 0
    have h1 : Bialgebra.counitAlgHom k A (conjAlgEquiv g x) = 0 :=
      identityComponentIdeal_le_ker_counit k A hx
    have h2 := AlgHom.congr_fun (counit_comp_conjAlgEquiv g) x
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using h2.symm.trans h1

/-- **Key Theorem**: `identityComponentIdeal k A` is a Hopf ideal of `A`! -/
instance isHopfIdeal_identityComponentIdeal :
    (identityComponentIdeal k A).IsHopfIdeal k := by
  let p₀ := identityComponentIdeal k A
  have hcounit : ∀ ⦃x : A⦄, x ∈ p₀ → Coalgebra.counit (R := k) x = 0 :=
    fun x hx => identityComponentIdeal_le_ker_counit k A hx
  have hanti : ∀ ⦃x : A⦄, x ∈ p₀ → HopfAlgebra.antipode k x ∈ p₀ := by
    have hcomap : Ideal.comap (antipodeAlgEquiv (k := k) (A := A)).toRingHom p₀ = p₀ := by
      apply eq_identityComponentIdeal_of_mem_minimalPrimes
      · exact (comap_mem_minimalPrimes_iff (antipodeAlgEquiv (k := k) (A := A)).toRingEquiv _).mpr
          (identityComponentIdeal_mem_minimalPrimes k A)
      · intro x hx
        change Coalgebra.counit (R := k) x = 0
        have h1 : Coalgebra.counit (R := k) (HopfAlgebra.antipode k x) = 0 :=
          identityComponentIdeal_le_ker_counit k A hx
        have h2 := LinearMap.congr_fun (HopfAlgebra.counit_comp_antipode (R := k) (A := A)) x
        simpa only [LinearMap.comp_apply] using h2.symm.trans h1
    intro x hx
    have : x ∈ Ideal.comap (antipodeAlgEquiv (k := k) (A := A)).toRingHom p₀ := by rwa [hcomap]
    exact this
  have hcomul : ∀ ⦃x : A⦄, x ∈ p₀ →
      TensorProduct.map (p₀.restrictScalars k).mkQ (p₀.restrictScalars k).mkQ
        (Coalgebra.comul (R := k) x) = 0 := by
    let ψ : A →ₐ[k] (A ⧸ p₀) ⊗[k] (A ⧸ p₀) :=
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k p₀) (Ideal.Quotient.mkₐ k p₀)).comp
        (Bialgebra.comulAlgHom k A)
    have : IsDomain (A ⧸ p₀) := Ideal.Quotient.isDomain p₀
    have : IsDomain ((A ⧸ p₀) ⊗[k] (A ⧸ p₀)) :=
      isDomain_tensorProduct_of_isAlgClosed (k := k) (A := A ⧸ p₀) (B := A ⧸ p₀)
    have : (RingHom.ker ψ.toRingHom).IsPrime := RingHom.ker_isPrime ψ.toRingHom
    have hker_le : RingHom.ker ψ.toRingHom ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
      intro x hx
      let ε₀ : (A ⧸ p₀) →ₐ[k] k :=
        Ideal.Quotient.liftₐ p₀ (Bialgebra.counitAlgHom k A) (fun _ hy => hcounit hy)
      let F : (A ⧸ p₀) ⊗[k] (A ⧸ p₀) →ₐ[k] k :=
        (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map ε₀ ε₀)
      have hF : F.comp ψ = Bialgebra.counitAlgHom k A := by
        have h1 : F.comp ψ = ((1 : WithConv (A →ₐ[k] k)) * (1 : WithConv (A →ₐ[k] k))).ofConv := by
          ext a
          have hmap : (Algebra.TensorProduct.map ε₀ ε₀).comp
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k p₀) (Ideal.Quotient.mkₐ k p₀)) =
              Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (Bialgebra.counitAlgHom k A) := by
            ext b <;> rfl
          change (Algebra.TensorProduct.lmul' k)
            (((Algebra.TensorProduct.map ε₀ ε₀).comp
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k p₀) (Ideal.Quotient.mkₐ k p₀)))
              (Coalgebra.comul (R := k) a)) = _
          rw [hmap]
          rfl
        rw [h1, mul_one]
        rfl
      change Bialgebra.counitAlgHom k A x = 0
      have hFx : F (ψ x) = 0 := by rw [show ψ x = 0 from hx, map_zero]
      have := AlgHom.congr_fun hF x
      simpa only [AlgHom.comp_apply] using this.symm.trans hFx
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A))
      (J := RingHom.ker ψ.toRingHom) bot_le
    have hqp₀ : q = p₀ :=
      eq_identityComponentIdeal_of_mem_minimalPrimes k A hq (le_trans hqle hker_le)
    intro x hx
    exact hqle (hqp₀.symm ▸ hx)
  exact { counit_eq_zero := hcounit, map_mkQ_comul_eq_zero := hcomul, antipode_mem := hanti }

/-- The **reduced identity component** `Spec (A ⧸ p₀)` of a finite-type affine group scheme
`G = Spec A` over an algebraically closed field `k`. It is `G°` if `A` is reduced, and `(G°)_red` in general. -/
noncomputable def identityComponent : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (identityComponentIdeal k A)

instance isDomain_quotient_identityComponentIdeal :
    IsDomain (A ⧸ identityComponentIdeal k A) :=
  Ideal.Quotient.isDomain (identityComponentIdeal k A)

instance isReduced_identityComponent :
    IsReduced (identityComponent k A).carrier.left := by
  change IsReduced (Spec ↧(A ⧸ identityComponentIdeal k A))
  infer_instance

instance smooth_identityComponent :
    Smooth (identityComponent k A).carrier.hom :=
  isSmooth_spec_of_isReduced_of_isAlgClosed (k := k) (A := A ⧸ identityComponentIdeal k A)

instance geometricallyIntegral_identityComponent :
    GeometricallyIntegral (identityComponent k A).carrier.hom :=
  geometricallyIntegral_spec_of_isAlgClosed (k := k) (A := A ⧸ identityComponentIdeal k A)

instance geometricallyConnected_identityComponent :
    GeometricallyConnected (identityComponent k A).carrier.hom :=
  geometricallyConnected_spec_of_isAlgClosed (k := k) (A := A ⧸ identityComponentIdeal k A)

instance connectedSpace_identityComponent :
    ConnectedSpace (identityComponent k A).carrier.left := by
  change ConnectedSpace (Spec ↧(A ⧸ identityComponentIdeal k A))
  infer_instance

/-- `G°` is a scheme-theoretically normal closed subgroup scheme of `G` (when `A` is reduced). -/
instance isNormal_identityComponent [_root_.IsReduced A] :
    (identityComponent k A).IsNormal := by
  rw [identityComponent, ClosedSubgroupScheme.isNormal_ofHopfIdeal_iff_kPoints]
  refine ⟨fun x hx g => ?_⟩
  rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff] at hx ⊢
  let gA := (affinePointsEquiv (R := k) (A := A) (T := k)).symm g
  let xA := (affinePointsEquiv (R := k) (A := A) (T := k)).symm x
  intro a ha
  have hconj_eq : (Spec.preimage (ClosedSubgroupScheme.affineLeft (g * x * g⁻¹))).hom a =
      (gA * xA * gA⁻¹).ofConv a := by
    have h1 : g * x * g⁻¹ = affinePointsEquiv (gA * xA * gA⁻¹) := by
      simp [gA, xA]
    rw [h1]
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (gA * xA * gA⁻¹))).ofConv) a = _
    rw [MulEquiv.symm_apply_apply]
  rw [hconj_eq]
  have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv xA gA) a
  rw [← hcomp]
  have ha' : conjAlgEquiv gA a ∈ identityComponentIdeal k A := by
    rw [← comap_conjAlgEquiv_identityComponentIdeal k A gA] at ha
    exact ha
  have hx' := hx (conjAlgEquiv gA a) ha'
  have hx_eq : (Spec.preimage (ClosedSubgroupScheme.affineLeft x)).hom (conjAlgEquiv gA a) =
      xA.ofConv (conjAlgEquiv gA a) := by
    have h1 : x = affinePointsEquiv xA := by simp [xA]
    rw [h1]
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv xA)).ofConv) _ = _
    rw [MulEquiv.symm_apply_apply]
  exact hx_eq.symm.trans hx'

/-- `G°` has finite index in `G(k)`. -/
theorem finite_quotient_identityComponent :
    Finite (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k) ⧸
      (identityComponent k A).pointsSubgroup (baseSpec k)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  let φ : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k) → minimalPrimes A := fun g =>
    let gA := (affinePointsEquiv (R := k) (A := A) (T := k)).symm g
    ⟨Ideal.comap (rightTransAlgEquiv gA⁻¹).toRingHom (identityComponentIdeal k A),
      (comap_mem_minimalPrimes_iff (rightTransAlgEquiv gA⁻¹).toRingEquiv _).mpr
        (identityComponentIdeal_mem_minimalPrimes k A)⟩
  have hmem_G0 : ∀ g : WithConv (A →ₐ[k] k),
      affinePointsEquiv g ∈ (identityComponent k A).pointsSubgroup (baseSpec k) ↔
        Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom (identityComponentIdeal k A) =
          identityComponentIdeal k A := by
    intro g
    let p₀ := identityComponentIdeal k A
    constructor
    · intro hg
      have hkill : ∀ a ∈ p₀, g.ofConv a = 0 := by
        intro a ha
        have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff
          p₀ _).mp hg a ha
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0 at h1
        rwa [MulEquiv.symm_apply_apply] at h1
      have hkill_inv : ∀ a ∈ p₀, g⁻¹.ofConv a = 0 := fun a ha =>
        hkill (HopfAlgebra.antipode k a) (Ideal.IsHopfIdeal.antipode_mem ha)
      have hle : p₀ ≤ Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p₀ := by
        intro a ha
        let p₀M : Submodule k A := p₀.restrictScalars k
        have hcom : TensorProduct.map p₀M.mkQ p₀M.mkQ (Coalgebra.comul (R := k) a) = 0 :=
          Submodule.IsCoideal.map_mkQ_comul_eq_zero ha
        let gInvLift : (A ⧸ p₀M) →ₗ[k] k := p₀M.liftQ g⁻¹.ofConv.toLinearMap hkill_inv
        let F : (A ⧸ p₀M) ⊗[k] (A ⧸ p₀M) →ₗ[k] (A ⧸ p₀M) :=
          (TensorProduct.rid k (A ⧸ p₀M)).toLinearMap ∘ₗ gInvLift.lTensor (A ⧸ p₀M)
        have hF : F ∘ₗ TensorProduct.map p₀M.mkQ p₀M.mkQ =
            p₀M.mkQ ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ g⁻¹.ofConv.toLinearMap.lTensor A := by
          apply TensorProduct.ext'; intro a₁ a₂
          simp [F, TensorProduct.rid_tmul, gInvLift]
          rfl
        have h0 : p₀M.mkQ (rightTransAlgHom g⁻¹ a) = 0 := by
          have h1 := LinearMap.congr_fun hF (Coalgebra.comul (R := k) a)
          have h2 : p₀M.mkQ ((TensorProduct.rid k A)
              (g⁻¹.ofConv.toLinearMap.lTensor A (Coalgebra.comul (R := k) a))) =
              p₀M.mkQ (rightTransAlgHom g⁻¹ a) :=
            congrArg p₀M.mkQ (LinearMap.congr_fun (rightTransAlgHom_toLinearMap g⁻¹) a).symm
          rw [← h2]
          change (p₀M.mkQ ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
            g⁻¹.ofConv.toLinearMap.lTensor A) (Coalgebra.comul (R := k) a) = 0
          rw [← h1]
          change F (TensorProduct.map p₀M.mkQ p₀M.mkQ (Coalgebra.comul (R := k) a)) = 0
          rw [hcom, map_zero]
        change rightTransAlgHom g⁻¹ a ∈ p₀M
        exact (Submodule.Quotient.mk_eq_zero p₀M).mp h0
      have hmin := (comap_mem_minimalPrimes_iff (rightTransAlgEquiv g⁻¹).toRingEquiv p₀).mpr
        (identityComponentIdeal_mem_minimalPrimes k A)
      exact le_antisymm (hmin.2 (identityComponentIdeal_mem_minimalPrimes k A).1 hle) hle
    · intro hcomap
      rw [identityComponent, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
      intro a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0
      rw [MulEquiv.symm_apply_apply]
      have h1 : (1 * g).ofConv a = (Bialgebra.counitAlgHom k A) (rightTransAlgHom g a) :=
        (AlgHom.congr_fun (comp_rightTransAlgHom 1 g) a).symm
      rw [one_mul] at h1
      rw [h1]
      apply identityComponentIdeal_le_ker_counit k A
      have h3 : rightTransAlgHom g⁻¹ (rightTransAlgHom g a) = a := by
        rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one]
        rfl
      have hmem : rightTransAlgHom g a ∈ Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p₀ := by
        change rightTransAlgHom g⁻¹ (rightTransAlgHom g a) ∈ p₀
        rw [h3]; exact ha
      rwa [hcomap] at hmem
  let ψ : (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k) ⧸
      (identityComponent k A).pointsSubgroup (baseSpec k)) → minimalPrimes A :=
    Quotient.lift φ (fun g₁ g₂ hrel => by
      have hrel' : g₁⁻¹ * g₂ ∈ (identityComponent k A).pointsSubgroup (baseSpec k) :=
        (QuotientGroup.leftRel_apply).mp hrel
      set x₁ := (affinePointsEquiv (R := k) (A := A) (T := k)).symm g₁
      set x₂ := (affinePointsEquiv (R := k) (A := A) (T := k)).symm g₂
      have hmem : affinePointsEquiv (x₁⁻¹ * x₂) ∈
          (identityComponent k A).pointsSubgroup (baseSpec k) := by
        simpa [x₁, x₂] using hrel'
      have hfix := (hmem_G0 (x₁⁻¹ * x₂)).mp hmem
      apply Subtype.ext
      change Ideal.comap (rightTransAlgEquiv x₁⁻¹).toRingHom (identityComponentIdeal k A) =
        Ideal.comap (rightTransAlgEquiv x₂⁻¹).toRingHom (identityComponentIdeal k A)
      have hmul : (rightTransAlgEquiv x₂⁻¹).toRingHom =
          (rightTransAlgEquiv (x₁⁻¹ * x₂)⁻¹).toRingHom.comp (rightTransAlgEquiv x₁⁻¹).toRingHom := by
        ext a
        change rightTransAlgHom x₂⁻¹ a = rightTransAlgHom (x₁⁻¹ * x₂)⁻¹ (rightTransAlgHom x₁⁻¹ a)
        rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, mul_inv_rev, inv_inv, mul_assoc,
          mul_inv_cancel, mul_one]
      rw [hmul, ← Ideal.comap_comap, hfix])
  have hψ_inj : Function.Injective ψ := by
    intro c₁ c₂ hEq
    induction c₁ using Quotient.inductionOn with | h g₁ =>
    induction c₂ using Quotient.inductionOn with | h g₂ =>
    rw [QuotientGroup.eq]
    set x₁ := (affinePointsEquiv (R := k) (A := A) (T := k)).symm g₁
    set x₂ := (affinePointsEquiv (R := k) (A := A) (T := k)).symm g₂
    have hEq' : Ideal.comap (rightTransAlgEquiv x₁⁻¹).toRingHom (identityComponentIdeal k A) =
        Ideal.comap (rightTransAlgEquiv x₂⁻¹).toRingHom (identityComponentIdeal k A) :=
      congrArg Subtype.val hEq
    have hfix : Ideal.comap (rightTransAlgEquiv (x₁⁻¹ * x₂)⁻¹).toRingHom
        (identityComponentIdeal k A) = identityComponentIdeal k A := by
      have hmul : (rightTransAlgEquiv x₂⁻¹).toRingHom =
          (rightTransAlgEquiv (x₁⁻¹ * x₂)⁻¹).toRingHom.comp (rightTransAlgEquiv x₁⁻¹).toRingHom := by
        ext a
        change rightTransAlgHom x₂⁻¹ a = rightTransAlgHom (x₁⁻¹ * x₂)⁻¹ (rightTransAlgHom x₁⁻¹ a)
        rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, mul_inv_rev, inv_inv, mul_assoc,
          mul_inv_cancel, mul_one]
      rw [hmul, ← Ideal.comap_comap] at hEq'
      ext a
      have := SetLike.ext_iff.mp hEq' ((rightTransAlgEquiv x₁) a)
      have hcancel : rightTransAlgEquiv x₁⁻¹ (rightTransAlgEquiv x₁ a) = a := by
        change rightTransAlgHom x₁⁻¹ (rightTransAlgHom x₁ a) = a
        rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one]
        rfl
      simpa [hcancel] using this.symm
    have hmem := (hmem_G0 (x₁⁻¹ * x₂)).mpr hfix
    simpa [x₁, x₂] using hmem
  exact Finite.of_injective ψ hψ_inj

/-- The identity component `zeroLocus p₀` is clopen in `Spec A`. -/
lemma isClopen_zeroLocus_identityComponentIdeal :
    IsClopen (PrimeSpectrum.zeroLocus (identityComponentIdeal k A : Set A)) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let p₀ := identityComponentIdeal k A
  let others : Finset (Ideal A) := hfin.toFinset.erase p₀
  refine ⟨PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
  have hcompl : (PrimeSpectrum.zeroLocus (p₀ : Set A))ᶜ =
      ⋃ q ∈ others, PrimeSpectrum.zeroLocus (q : Set A) := by
    ext x
    simp only [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.mem_iUnion, exists_prop]
    constructor
    · intro hnot
      obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A))
        (J := x.asIdeal) bot_le
      have hne : q ≠ p₀ := fun h => hnot (h ▸ hqle)
      exact ⟨q, Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hq⟩, hqle⟩
    · rintro ⟨q, hq, hqle⟩ hp₀le
      have hqmin : q ∈ minimalPrimes A := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hq)
      have hne : q ≠ p₀ := Finset.ne_of_mem_erase hq
      have hcop := minimalPrimes_pairwise_isCoprime k A
        (identityComponentIdeal_mem_minimalPrimes k A) hqmin hne.symm
      rw [Ideal.isCoprime_iff_sup_eq] at hcop
      have htop : (⊤ : Ideal A) ≤ x.asIdeal := hcop ▸ sup_le hp₀le hqle
      exact x.isPrime.ne_top (top_le_iff.mp htop)
  rw [← isClosed_compl_iff, hcompl]
  exact others.finite_toSet.isClosed_biUnion fun q _ => PrimeSpectrum.isClosed_zeroLocus _

/-- **Connectedness equivalences** for a reduced finite-type affine group scheme `Spec A` over
an algebraically closed field `k`. -/
theorem connectedSpace_spec_iff_identityComponentIdeal_eq_bot [_root_.IsReduced A] :
    ConnectedSpace (Spec ↧A) ↔ identityComponentIdeal k A = ⊥ := by
  let p₀ := identityComponentIdeal k A
  constructor
  · intro hconn
    have : PreconnectedSpace (PrimeSpectrum A) := hconn.toPreconnectedSpace
    have hclopen := isClopen_zeroLocus_identityComponentIdeal k A
    have hne : (PrimeSpectrum.zeroLocus (p₀ : Set A)).Nonempty := by
      have : (RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _
          (fun c => ⟨algebraMap k A c, (Bialgebra.counitAlgHom k A).commutes c⟩)
      exact ⟨⟨RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom, inferInstance⟩,
        identityComponentIdeal_le_ker_counit k A⟩
    have huniv : PrimeSpectrum.zeroLocus (p₀ : Set A) = Set.univ :=
      hclopen.eq_univ hne
    ext a
    simp only [Ideal.mem_bot]
    constructor
    · intro ha
      have hnil : a ∈ nilradical A := by
        rw [nilradical_eq_sInf, Ideal.mem_sInf]
        intro q hq
        have hx : (⟨q, hq⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus (p₀ : Set A) := by
          rw [huniv]; trivial
        exact hx ha
      exact IsNilpotent.eq_zero hnil
    · intro ha; rw [ha]; exact p₀.zero_mem
  · intro hbot
    have hp : (⊥ : Ideal A).IsPrime := hbot ▸ identityComponentIdeal_isPrime k A
    have : Nontrivial A := nontrivial_of_ne (1 : A) 0 fun h10 =>
      hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (h10.symm ▸ Ideal.zero_mem _) isUnit_one)
    have : NoZeroDivisors A := ⟨fun {a b} hab => by
      simpa [Ideal.mem_bot] using hp.mem_or_mem (show a * b ∈ (⊥ : Ideal A) from hab)⟩
    have : IsDomain A := NoZeroDivisors.to_isDomain A
    infer_instance

include k in
theorem connectedSpace_spec_iff_isDomain [_root_.IsReduced A] :
    ConnectedSpace (Spec ↧A) ↔ IsDomain A := by
  rw [connectedSpace_spec_iff_identityComponentIdeal_eq_bot k A]
  constructor
  · intro hbot
    have hp : (⊥ : Ideal A).IsPrime := hbot ▸ identityComponentIdeal_isPrime k A
    have : Nontrivial A := nontrivial_of_ne (1 : A) 0 fun h10 =>
      hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (h10.symm ▸ Ideal.zero_mem _) isUnit_one)
    have : NoZeroDivisors A := ⟨fun {a b} hab => by
      simpa [Ideal.mem_bot] using hp.mem_or_mem (show a * b ∈ (⊥ : Ideal A) from hab)⟩
    exact NoZeroDivisors.to_isDomain A
  · intro _
    exact (eq_identityComponentIdeal_of_mem_minimalPrimes k A
      ⟨⟨Ideal.isPrime_bot, bot_le⟩, fun _ _ _ => bot_le⟩ bot_le).symm

theorem connectedSpace_spec_iff_geometricallyConnected [_root_.IsReduced A] :
    ConnectedSpace (Spec ↧A) ↔
      GeometricallyConnected ((Spec ↧A).asOver (Spec ↧k)).hom := by
  constructor
  · intro hconn
    have : IsDomain A := (connectedSpace_spec_iff_isDomain k A).mp hconn
    exact geometricallyConnected_spec_of_isAlgClosed (k := k) (A := A)
  · intro hgc
    exact @GeometricallyConnected.connectedSpace_of_subsingleton _ _
      ((Spec ↧A).asOver (Spec ↧k)).hom hgc _ _

/-- **Universal property of `G°`**: every reduced locally-of-finite-type connected closed subgroup
scheme `H` of `G = Spec A` is contained in `G° = identityComponent k A`. -/
theorem le_identityComponent_of_connected
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    [IsReduced H.carrier.left] [LocallyOfFiniteType H.carrier.hom]
    [ConnectedSpace H.carrier.left] :
    H ≤ identityComponent k A := by
  let p₀ := identityComponentIdeal k A
  let Z : Set ((Spec ↧A).asOver (Spec ↧k)).left := PrimeSpectrum.zeroLocus (p₀ : Set A)
  have hclopen : IsClopen Z := isClopen_zeroLocus_identityComponentIdeal k A
  have hpre_clopen : IsClopen (H.incl.left ⁻¹' Z) :=
    ⟨hclopen.1.preimage H.incl.left.continuous, hclopen.2.preimage H.incl.left.continuous⟩
  have hpre_ne : (H.incl.left ⁻¹' Z).Nonempty := by
    let eH : H.carrier.left := η[H.carrier].left (IsLocalRing.closedPoint k)
    refine ⟨eH, ?_⟩
    have hη : H.incl.left eH = η[(Spec ↧A).asOver (Spec ↧k)].left (IsLocalRing.closedPoint k) :=
      congrArg (fun f : 𝟙_ (Over (Spec ↧k)) ⟶ (Spec ↧A).asOver (Spec ↧k) =>
        f.left (IsLocalRing.closedPoint k)) (IsMonHom.one_hom H.incl)
    rw [Set.mem_preimage, hη]
    change p₀ ≤ (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k A).toRingHom)
      (IsLocalRing.closedPoint k)).asIdeal
    have hker : (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k A).toRingHom)
        (IsLocalRing.closedPoint k)).asIdeal =
        RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
      ext a
      change (Bialgebra.counitAlgHom k A a) ∈ (IsLocalRing.closedPoint k).asIdeal ↔
        Bialgebra.counitAlgHom k A a = 0
      rw [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint k).asIdeal]
      simp
    rw [hker]
    exact identityComponentIdeal_le_ker_counit k A
  have hpre_univ : H.incl.left ⁻¹' Z = Set.univ := hpre_clopen.eq_univ hpre_ne
  rw [identityComponent, ClosedSubgroupScheme.le_ofHopfIdeal_iff_pointsSubgroup_le]
  rintro g ⟨h, rfl⟩
  rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
  intro a ha
  let x : H.carrier.left := h.left (IsLocalRing.closedPoint k)
  have hxZ : H.incl.left x ∈ Z := by
    have : x ∈ H.incl.left ⁻¹' Z := by rw [hpre_univ]; trivial
    exact this
  let f : Spec ↧k ⟶ Spec ↧A := ClosedSubgroupScheme.affineLeft (h ≫ H.incl)
  have hgx : Spec.map (Spec.preimage f) (IsLocalRing.closedPoint k) = H.incl.left x := by
    rw [Spec.map_preimage]
    rfl
  have hmem : (Spec.preimage f).hom a ∈ (IsLocalRing.closedPoint k).asIdeal := by
    have := hxZ ha
    rw [← hgx] at this
    exact this
  rw [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint k).asIdeal] at hmem
  exact hmem

end Homogeneity

/-! ### 4. Identity component of an arbitrary closed subgroup scheme -/

section SubgroupIdentityComponent

variable (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- For any closed subgroup scheme `H` of `Spec A` (with `A` finitely generated over `k = k̄`),
the Hopf ideal cutting out `(H°)_red` inside `A`: the preimage of `identityComponentIdeal k (A ⧸ I_H)`
where `I_H = vanishingIdeal k A (H(k))`. -/
noncomputable def ClosedSubgroupScheme.identityComponentIdeal
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) : Ideal A :=
  let I := vanishingIdeal k A ((H.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)
  Ideal.comap (Ideal.Quotient.mk I) (GroupScheme.identityComponentIdeal k (A ⧸ I))

instance ClosedSubgroupScheme.isPrime_identityComponentIdeal
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    (H.identityComponentIdeal k A).IsPrime :=
  Ideal.comap_isPrime _ _

instance ClosedSubgroupScheme.isHopfIdeal_identityComponentIdeal
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    (H.identityComponentIdeal k A).IsHopfIdeal k := by
  let I := vanishingIdeal k A ((H.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)
  let p₀ := GroupScheme.identityComponentIdeal k (A ⧸ I)
  let f : A →ₐc[k] ((A ⧸ I) ⧸ p₀) :=
    (Bialgebra.Quotient.mkBialgHom p₀).comp (Bialgebra.Quotient.mkBialgHom I)
  have hker : RingHom.ker f.toAlgHom.toRingHom = H.identityComponentIdeal k A := by
    ext a
    change Ideal.Quotient.mk p₀ (Ideal.Quotient.mk I a) = 0 ↔
      Ideal.Quotient.mk I a ∈ p₀
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← hker]
  exact isHopfIdeal_ker_bialgHom f

/-- The reduced identity component `(H°)_red` of an arbitrary closed subgroup scheme `H` of `Spec A`. -/
noncomputable def ClosedSubgroupScheme.identityComponent
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (H.identityComponentIdeal k A)

instance ClosedSubgroupScheme.isDomain_quotient_identityComponentIdeal
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    IsDomain (A ⧸ H.identityComponentIdeal k A) :=
  Ideal.Quotient.isDomain (H.identityComponentIdeal k A)

instance ClosedSubgroupScheme.isReduced_identityComponent
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    IsReduced (H.identityComponent k A).carrier.left := by
  change IsReduced (Spec ↧(A ⧸ H.identityComponentIdeal k A))
  infer_instance

instance ClosedSubgroupScheme.smooth_identityComponent
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    Smooth (H.identityComponent k A).carrier.hom :=
  isSmooth_spec_of_isReduced_of_isAlgClosed (k := k) (A := A ⧸ H.identityComponentIdeal k A)

instance ClosedSubgroupScheme.geometricallyConnected_identityComponent
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    GeometricallyConnected (H.identityComponent k A).carrier.hom :=
  geometricallyConnected_spec_of_isAlgClosed (k := k) (A := A ⧸ H.identityComponentIdeal k A)

instance ClosedSubgroupScheme.connectedSpace_identityComponent
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    ConnectedSpace (H.identityComponent k A).carrier.left := by
  change ConnectedSpace (Spec ↧(A ⧸ H.identityComponentIdeal k A))
  infer_instance

/-- `H° ≤ H_red ≤ H`. -/
lemma ClosedSubgroupScheme.identityComponent_le_reducedSubgroup
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    H.identityComponent k A ≤ reducedSubgroup k A H := by
  let I := vanishingIdeal k A ((H.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)
  rw [identityComponent, reducedSubgroup, zariskiClosurePoints, zariskiClosure,
    ofHopfIdeal_le_ofHopfIdeal_iff]
  intro a ha
  change Ideal.Quotient.mk I a ∈ GroupScheme.identityComponentIdeal k (A ⧸ I)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact Ideal.zero_mem _

lemma ClosedSubgroupScheme.identityComponent_le
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    H.identityComponent k A ≤ H :=
  le_trans (H.identityComponent_le_reducedSubgroup k A) (reducedSubgroup_le k A H)

/-- Universal property: every reduced connected locally-of-finite-type closed subgroup scheme
`K ≤ H` is contained in `H°`. -/
theorem ClosedSubgroupScheme.le_identityComponent_of_connected
    {H K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    [IsReduced K.carrier.left] [LocallyOfFiniteType K.carrier.hom]
    [ConnectedSpace K.carrier.left] (hKH : K ≤ H) :
    K ≤ H.identityComponent k A := by
  let I := vanishingIdeal k A ((H.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)
  have hKred : K ≤ ofHopfIdeal k A I := by
    rw [le_ofHopfIdeal_iff_pointsSubgroup_le]
    have h1 := pointsSubgroup_mono hKH (baseSpec k)
    have h2 := reducedSubgroup_pointsSubgroup k A H
    exact h1.trans h2.symm.le
  let K' : ClosedSubgroupScheme ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) :=
    { carrier := K.carrier
      incl := factor hKred
      isMonHom := isMonHom_factor hKred
      isClosedImmersion := isClosedImmersion_factor hKred }
  have hK'le : K' ≤ GroupScheme.identityComponent k (A ⧸ I) :=
    @GroupScheme.le_identityComponent_of_connected k (A ⧸ I) _ _ _ _ _ K'
      ‹IsReduced K.carrier.left› ‹LocallyOfFiniteType K.carrier.hom› ‹ConnectedSpace K.carrier.left›
  rw [identityComponent, le_ofHopfIdeal_iff_pointsSubgroup_le]
  intro g hg
  obtain ⟨x, hx⟩ := hg
  have hxK' : x ≫ factor hKred ∈ K'.pointsSubgroup (baseSpec k) := ⟨x, rfl⟩
  have hxG0 : x ≫ factor hKred ∈
      (GroupScheme.identityComponent k (A ⧸ I)).pointsSubgroup (baseSpec k) :=
    pointsSubgroup_mono hK'le (baseSpec k) hxK'
  rw [mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
  intro a ha
  have hval := (mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff
    (GroupScheme.identityComponentIdeal k (A ⧸ I)) _).mp hxG0 (Ideal.Quotient.mk I a) ha
  let gL : Spec ↧k ⟶ Spec ↧A := affineLeft g
  let fL : Spec ↧k ⟶ Spec ↧(A ⧸ I) := affineLeft (x ≫ factor hKred)
  have hcomm : Spec.preimage gL =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage fL := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage gL, Spec.map_preimage fL]
    change g.left = (x ≫ factor hKred).left ≫ (ofHopfIdeal k A I).incl.left
    rw [← hx, ← Over.comp_left, Category.assoc, factor_comp_incl]
    rfl
  change (Spec.preimage gL).hom a = 0
  rw [hcomm]
  exact hval

/-- If `H` is a normal closed subgroup scheme of `Spec A` (with `A` reduced), then `H°` is also
a normal closed subgroup scheme of `Spec A`. -/
theorem ClosedSubgroupScheme.isNormal_identityComponent_of_isNormal [_root_.IsReduced A]
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) [H.IsNormal] :
    (H.identityComponent k A).IsNormal := by
  rw [identityComponent, isNormal_ofHopfIdeal_iff_kPoints]
  refine ⟨fun x hx g => ?_⟩
  let gA := (affinePointsEquiv (R := k) (A := A) (T := k)).symm g
  let I := vanishingIdeal k A ((H.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)
  have hconjI : ∀ a ∈ I, conjAlgEquiv gA a ∈ I := by
    intro a ha h hh
    have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv h gA) a
    change h.ofConv (conjAlgEquiv gA a) = (gA * h * gA⁻¹).ofConv a at hcomp
    rw [hcomp]
    have hnorm : (H.pointsSubgroup (baseSpec k)).Normal := inferInstance
    have hh' : affinePointsEquiv h ∈ H.pointsSubgroup (baseSpec k) := hh
    have hmem : affinePointsEquiv (gA * h * gA⁻¹) ∈ H.pointsSubgroup (baseSpec k) := by
      simpa using hnorm.conj_mem _ hh' (affinePointsEquiv gA)
    exact ha (gA * h * gA⁻¹) hmem
  have hconjI_inv : ∀ a ∈ I, (conjAlgEquiv gA).symm a ∈ I := by
    intro a ha h hh
    have hval := AlgHom.congr_fun (comp_conjAlgEquiv_symm h gA) a
    change h.ofConv ((conjAlgEquiv gA).symm a) = (gA⁻¹ * h * gA).ofConv a at hval
    rw [hval]
    have hnorm : (H.pointsSubgroup (baseSpec k)).Normal := inferInstance
    have hh' : affinePointsEquiv h ∈ H.pointsSubgroup (baseSpec k) := hh
    have hmem : affinePointsEquiv (gA⁻¹ * h * gA) ∈ H.pointsSubgroup (baseSpec k) := by
      have h1 := hnorm.conj_mem _ hh' (affinePointsEquiv gA⁻¹)
      simpa using h1
    exact ha (gA⁻¹ * h * gA) hmem
  let ebarFwd : (A ⧸ I) →ₐ[k] (A ⧸ I) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k I).comp (conjAlgEquiv gA).toAlgHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hconjI a ha))
  let ebarInv : (A ⧸ I) →ₐ[k] (A ⧸ I) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k I).comp (conjAlgEquiv gA).symm.toAlgHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hconjI_inv a ha))
  let ebar : (A ⧸ I) ≃ₐ[k] (A ⧸ I) :=
    AlgEquiv.ofAlgHom ebarFwd ebarInv
      (by
        apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I (conjAlgEquiv gA ((conjAlgEquiv gA).symm a)) = Ideal.Quotient.mk I a
        simp)
      (by
        apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I ((conjAlgEquiv gA).symm (conjAlgEquiv gA a)) = Ideal.Quotient.mk I a
        simp)
  have hebar_p₀ : Ideal.comap ebar.toRingHom (GroupScheme.identityComponentIdeal k (A ⧸ I)) =
      GroupScheme.identityComponentIdeal k (A ⧸ I) := by
    apply eq_identityComponentIdeal_of_mem_minimalPrimes
    · exact (comap_mem_minimalPrimes_iff ebar.toRingEquiv _).mpr
        (identityComponentIdeal_mem_minimalPrimes k (A ⧸ I))
    · intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 : Bialgebra.counitAlgHom k (A ⧸ I) (ebar (Ideal.Quotient.mk I a)) = 0 :=
        identityComponentIdeal_le_ker_counit k (A ⧸ I) hz
      change Bialgebra.counitAlgHom k A (conjAlgEquiv gA a) = 0 at h1
      have h2 := AlgHom.congr_fun (counit_comp_conjAlgEquiv gA) a
      change Bialgebra.counitAlgHom k A a = 0
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using h2.symm.trans h1
  rw [mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff] at hx ⊢
  let xA := (affinePointsEquiv (R := k) (A := A) (T := k)).symm x
  intro a ha
  have hconj_eq : (Spec.preimage (affineLeft (g * x * g⁻¹))).hom a =
      (gA * xA * gA⁻¹).ofConv a := by
    have h1 : g * x * g⁻¹ = affinePointsEquiv (gA * xA * gA⁻¹) := by simp [gA, xA]
    rw [h1]
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (gA * xA * gA⁻¹))).ofConv) a = _
    rw [MulEquiv.symm_apply_apply]
  rw [hconj_eq]
  have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv xA gA) a
  rw [← hcomp]
  have ha' : conjAlgEquiv gA a ∈ H.identityComponentIdeal k A := by
    change Ideal.Quotient.mk I (conjAlgEquiv gA a) ∈ GroupScheme.identityComponentIdeal k (A ⧸ I)
    have hmem : Ideal.Quotient.mk I a ∈
        Ideal.comap ebar.toRingHom (GroupScheme.identityComponentIdeal k (A ⧸ I)) := by
      rw [hebar_p₀]; exact ha
    exact hmem
  have hx' := hx (conjAlgEquiv gA a) ha'
  have hx_eq : (Spec.preimage (affineLeft x)).hom (conjAlgEquiv gA a) =
      xA.ofConv (conjAlgEquiv gA a) := by
    have h1 : x = affinePointsEquiv xA := by simp [xA]
    rw [h1]
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv xA)).ofConv) _ = _
    rw [MulEquiv.symm_apply_apply]
  exact hx_eq.symm.trans hx'

end SubgroupIdentityComponent


/-- Every bialgebra homomorphism between Hopf algebras commutes with the antipode. -/
lemma bialgHom_map_antipode {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (f : B →ₐc[k] A) (x : B) :
    f (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (f x) := by
  have hL : f.toAlgHom.convPostcomp (WithConv.toConv (HopfAlgebra.antipode k)) *
      f.toAlgHom.convPostcomp (WithConv.toConv LinearMap.id) = 1 := by
    rw [← map_mul, LinearMap.antipode_mul_id, map_one]
  have hR : f.toCoalgHom.convPrecomp (WithConv.toConv LinearMap.id) *
      f.toCoalgHom.convPrecomp (WithConv.toConv (HopfAlgebra.antipode k)) = 1 := by
    rw [← map_mul, LinearMap.id_mul_antipode, map_one]
  have hmid : f.toAlgHom.convPostcomp (WithConv.toConv LinearMap.id) =
      f.toCoalgHom.convPrecomp (WithConv.toConv LinearMap.id) := by
    apply WithConv.ofConv_injective; ext y; rfl
  rw [hmid] at hL
  have heq := left_inv_eq_right_inv hL hR
  exact LinearMap.congr_fun (congrArg WithConv.ofConv heq) x

end IdentityComponentModule

end GroupScheme

end AlgebraicGeometry

/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Lie.Adjoint
import Mathlib.RingTheory.PiTensorProduct
import AlgGroups.Structure.Tori.SolvableConjugacy

/-!
# Tuples `Gⁿ` of an affine group and simultaneous conjugation

For a commutative `k`-algebra `A` (the coordinate ring of `G = Spec A`) and a finite index type
`ι`, the coordinate ring of `G^ι` is the tensor power `TupleRing k A ι := ⨂[k] (_ : ι), A`
(Mathlib's `PiTensorProduct`). This file provides:

* `tupleSingle i : A →ₐ[k] TupleRing k A ι` (the `i`-th coordinate, `a ↦ 1 ⊗ ⋯ ⊗ a ⊗ ⋯ ⊗ 1`),
  `tupleLift`, and the universal property `tupleHomEquiv : (TupleRing k A ι →ₐ[k] S) ≃
  (ι → (A →ₐ[k] S))`; in particular `tuplePointsEquiv`: the `k`-points of `G^ι` are exactly the
  `ι`-tuples of `k`-points of `G`;
* functoriality `tupleMap`, `tupleMapEquiv`;
* `tupleIdeal I`: for `H = Spec (A ⧸ I)`, the ideal cutting out `H^ι` in `G^ι`, with
  `forall_mem_tupleIdeal_iff` (a point kills `tupleIdeal I` iff each entry kills `I`) and
  `range_comp_tupleMap_mk` (the points of `H^ι` are exactly the points of `G^ι` killing it);
* for a Hopf algebra `A` over a field `k`: simultaneous conjugation `tupleConj g`, with
  `tuplePointsEquiv_comp_tupleConj` (`y ↦ (g yᵢ g⁻¹)ᵢ` on points) and the scoped instances
  (`open scoped AlgebraicGeometry.GroupScheme.TupleConj`) of `G(k)` acting on the points of `G^ι`
  (`MulAction`) and on the coordinate ring `TupleRing k A ι` (`MulSemiringAction`, commuting with
  `k`), related by `apply_smul_tupleRing`: `y (g • b) = (g⁻¹ • y) b`.

This is the first module of the GIT infrastructure used in `CompleteReducibility.Tuples`. The Hopf algebra structure of `TupleRing` (`G^ι` as a
group) is not needed here; it is constructed in `AlgGroups.Structure.SimpleFactors.TupleHopf`
(`instHopfAlgebraTupleRing`), whose `k`-points are the product group `ι → G(k)`
(`tuplePointsMulEquiv`).
-/

open scoped TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Tuples

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] (ι : Type)

/-- The coordinate ring `A^{⊗ι}` of `G^ι` for `G = Spec A`. -/
abbrev TupleRing : Type u := ⨂[k] (_ : ι), A

variable {k A ι} [Fintype ι] [DecidableEq ι]

/-- The `i`-th coordinate inclusion `A →ₐ[k] A^{⊗ι}`, dual to the projection `G^ι → G`. -/
noncomputable def tupleSingle (i : ι) : A →ₐ[k] TupleRing k A ι :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => A) i

/-- The algebra map `A^{⊗ι} → S` determined by an `ι`-family of algebra maps `A → S`. -/
noncomputable def tupleLift {S : Type u} [CommRing S] [Algebra k S] (f : ι → (A →ₐ[k] S)) :
    TupleRing k A ι →ₐ[k] S :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k ι S).compLinearMap fun i => (f i).toLinearMap)
    (by simp)
    (by
      intro x y
      change ∏ i, f i ((x * y) i) = (∏ i, f i (x i)) * ∏ i, f i (y i)
      simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib])

@[simp]
lemma tupleLift_single {S : Type u} [CommRing S] [Algebra k S] (f : ι → (A →ₐ[k] S)) (i : ι)
    (a : A) : tupleLift f (tupleSingle i a) = f i a := by
  change PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra k ι S).compLinearMap fun i => (f i).toLinearMap)
      (PiTensorProduct.tprod k (MonoidHom.mulSingle (fun _ : ι => A) i a)) = f i a
  rw [PiTensorProduct.lift.tprod]
  change ∏ j, f j (MonoidHom.mulSingle (fun _ : ι => A) i a j) = f i a
  rw [Fintype.prod_eq_single i (fun j hj => by
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one])]
  simp

/-- Two algebra maps out of `A^{⊗ι}` agreeing on every coordinate are equal. -/
lemma tupleHom_ext {S : Type u} [CommRing S] [Algebra k S] {φ ψ : TupleRing k A ι →ₐ[k] S}
    (h : ∀ i, φ.comp (tupleSingle i) = ψ.comp (tupleSingle i)) : φ = ψ :=
  PiTensorProduct.algHom_ext fun i => h i

/-- Universal property of `A^{⊗ι}` (the coproduct of `ι` copies of `A`): algebra maps
`A^{⊗ι} → S` are `ι`-families of algebra maps `A → S`. -/
noncomputable def tupleHomEquiv (S : Type u) [CommRing S] [Algebra k S] :
    (TupleRing k A ι →ₐ[k] S) ≃ (ι → (A →ₐ[k] S)) where
  toFun φ i := φ.comp (tupleSingle i)
  invFun := tupleLift
  left_inv φ := tupleHom_ext fun i => AlgHom.ext fun a => by simp
  right_inv f := funext fun i => AlgHom.ext fun a => by simp

@[simp]
lemma tupleHomEquiv_apply {S : Type u} [CommRing S] [Algebra k S] (φ : TupleRing k A ι →ₐ[k] S)
    (i : ι) (a : A) : tupleHomEquiv S φ i a = φ (tupleSingle i a) := rfl

@[simp]
lemma tupleHomEquiv_symm_apply {S : Type u} [CommRing S] [Algebra k S] (f : ι → (A →ₐ[k] S)) :
    (tupleHomEquiv S).symm f = tupleLift f := rfl

/-- The `k`-points of `G^ι` are the `ι`-tuples of `k`-points of `G` (the latter as elements of
the convolution group `G(k) = WithConv (A →ₐ[k] k)`). -/
noncomputable def tuplePointsEquiv :
    (TupleRing k A ι →ₐ[k] k) ≃ (ι → WithConv (A →ₐ[k] k)) :=
  (tupleHomEquiv k).trans (Equiv.piCongrRight fun _ => (WithConv.equiv _).symm)

@[simp]
lemma tuplePointsEquiv_apply (y : TupleRing k A ι →ₐ[k] k) (i : ι) (a : A) :
    (tuplePointsEquiv y i).ofConv a = y (tupleSingle i a) := rfl

@[simp]
lemma tuplePointsEquiv_symm_single (f : ι → WithConv (A →ₐ[k] k)) (i : ι) (a : A) :
    tuplePointsEquiv.symm f (tupleSingle i a) = (f i).ofConv a :=
  tupleLift_single _ i a

/-! ### Functoriality -/

variable {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- `f^{⊗ι} : A^{⊗ι} →ₐ[k] B^{⊗ι}` for `f : A →ₐ[k] B` (dual to `Spec B ^ι → Spec A ^ι`). -/
noncomputable def tupleMap (f : A →ₐ[k] B) : TupleRing k A ι →ₐ[k] TupleRing k B ι :=
  tupleLift fun i => (tupleSingle i).comp f

@[simp]
lemma tupleMap_single (f : A →ₐ[k] B) (i : ι) (a : A) :
    tupleMap (ι := ι) f (tupleSingle i a) = tupleSingle i (f a) := by
  simp [tupleMap]

@[simp]
lemma tupleMap_id : tupleMap (ι := ι) (AlgHom.id k A) = AlgHom.id k _ :=
  tupleHom_ext fun i => AlgHom.ext fun a => by simp

lemma tupleMap_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    tupleMap (ι := ι) (g.comp f) = (tupleMap g).comp (tupleMap f) :=
  tupleHom_ext fun i => AlgHom.ext fun a => by simp

/-- Points of `Spec B ^ι` pushed to `Spec A ^ι` along `f` are the entrywise images. -/
@[simp]
lemma tupleHomEquiv_comp_tupleMap {S : Type u} [CommRing S] [Algebra k S] (f : A →ₐ[k] B)
    (φ : TupleRing k B ι →ₐ[k] S) (i : ι) :
    tupleHomEquiv S (φ.comp (tupleMap f)) i = (tupleHomEquiv S φ i).comp f :=
  AlgHom.ext fun a => by simp

/-- `e^{⊗ι}` for an algebra isomorphism `e`. -/
noncomputable def tupleMapEquiv (e : A ≃ₐ[k] B) : TupleRing k A ι ≃ₐ[k] TupleRing k B ι :=
  AlgEquiv.ofAlgHom (tupleMap e.toAlgHom) (tupleMap e.symm.toAlgHom)
    (by rw [← tupleMap_comp]; convert tupleMap_id (k := k) (A := B) (ι := ι); ext; simp)
    (by rw [← tupleMap_comp]; convert tupleMap_id (k := k) (A := A) (ι := ι); ext; simp)

@[simp]
lemma tupleMapEquiv_single (e : A ≃ₐ[k] B) (i : ι) (a : A) :
    tupleMapEquiv (ι := ι) e (tupleSingle i a) = tupleSingle i (e a) :=
  tupleMap_single _ i a

/-! ### Closed subvarieties `H^ι ⊆ G^ι` -/

/-- For `H = Spec (A ⧸ I)`, the ideal of `H^ι` in `G^ι`: generated by all coordinates of `I`. -/
noncomputable def tupleIdeal (I : Ideal A) : Ideal (TupleRing k A ι) :=
  Ideal.span (⋃ i, tupleSingle i '' (I : Set A))

omit [Fintype ι] in
lemma tupleSingle_mem_tupleIdeal {I : Ideal A} (i : ι) {a : A} (ha : a ∈ I) :
    tupleSingle i a ∈ tupleIdeal (k := k) I :=
  Ideal.subset_span (Set.mem_iUnion.2 ⟨i, a, ha, rfl⟩)

/-- A point of `G^ι` (with values in any `S`) kills `tupleIdeal I` iff each of its entries kills
`I`: so `H^ι(S)` is cut out of `G^ι(S)` by `tupleIdeal I`. -/
lemma forall_mem_tupleIdeal_iff {S : Type u} [CommRing S] [Algebra k S] (I : Ideal A)
    (φ : TupleRing k A ι →ₐ[k] S) :
    (∀ b ∈ tupleIdeal (k := k) I, φ b = 0) ↔ ∀ i, ∀ a ∈ I, tupleHomEquiv S φ i a = 0 := by
  constructor
  · intro h i a ha
    exact h _ (tupleSingle_mem_tupleIdeal i ha)
  · intro h b hb
    have hle : tupleIdeal (k := k) I ≤ RingHom.ker (φ : TupleRing k A ι →+* S) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨_, ⟨i, rfl⟩, a, ha, rfl⟩
      exact h i a ha
    exact hle hb

/-- The points of `H^ι = Spec (A ⧸ I) ^ι`, mapped into `G^ι`, are exactly the points of `G^ι`
killing `tupleIdeal I`. -/
lemma range_comp_tupleMap_mk {S : Type u} [CommRing S] [Algebra k S] (I : Ideal A) :
    Set.range (fun φ : TupleRing k (A ⧸ I) ι →ₐ[k] S => φ.comp (tupleMap (Ideal.Quotient.mkₐ k I)))
      = {φ | ∀ b ∈ tupleIdeal (k := k) I, φ b = 0} := by
  ext φ
  simp only [Set.mem_range, Set.mem_ofPred_eq, forall_mem_tupleIdeal_iff]
  constructor
  · rintro ⟨ψ, rfl⟩ i a ha
    rw [tupleHomEquiv_comp_tupleMap, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · intro h
    refine ⟨tupleLift fun i => Ideal.Quotient.liftₐ I (tupleHomEquiv S φ i) (h i), ?_⟩
    apply (tupleHomEquiv S).injective
    funext i
    rw [tupleHomEquiv_comp_tupleMap]
    ext a
    rw [AlgHom.comp_apply, tupleHomEquiv_apply, tupleLift_single]
    rfl

end Tuples

/-! ### Simultaneous conjugation -/

section Conj

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- Simultaneous conjugation by `g ∈ G(k)` on `A^{⊗ι}`: the comorphism of
`(x₁, …, xₙ) ↦ (g x₁ g⁻¹, …, g xₙ g⁻¹)` (see `tuplePointsEquiv_comp_tupleConj`). -/
noncomputable def tupleConj (g : WithConv (A →ₐ[k] k)) : TupleRing k A ι ≃ₐ[k] TupleRing k A ι :=
  tupleMapEquiv (conjAlgEquiv g)

@[simp]
lemma tupleConj_single (g : WithConv (A →ₐ[k] k)) (i : ι) (a : A) :
    tupleConj (ι := ι) g (tupleSingle i a) = tupleSingle i (conjAlgEquiv g a) :=
  tupleMapEquiv_single _ i a

lemma tupleConj_one_apply (b : TupleRing k A ι) : tupleConj 1 b = b := by
  have h : (tupleConj (ι := ι) (1 : WithConv (A →ₐ[k] k))).toAlgHom = AlgHom.id k _ :=
    tupleHom_ext fun i => AlgHom.ext fun a => by simp [conjAlgEquiv_one']
  exact AlgHom.congr_fun h b

/-- `conj_{g h} = conj_h ∘ conj_g` on `A^{⊗ι}`. -/
lemma tupleConj_mul_apply (g h : WithConv (A →ₐ[k] k)) (b : TupleRing k A ι) :
    tupleConj (g * h) b = tupleConj h (tupleConj g b) := by
  have e : (tupleConj (ι := ι) (g * h)).toAlgHom =
      (tupleConj h).toAlgHom.comp (tupleConj g).toAlgHom :=
    tupleHom_ext fun i => AlgHom.ext fun a => by
      simp [conjAlgEquiv_mul_eq_trans]
  exact AlgHom.congr_fun e b

/-- On points, `tupleConj g` is simultaneous conjugation `yᵢ ↦ g yᵢ g⁻¹`. -/
@[simp]
lemma tuplePointsEquiv_comp_tupleConj (g : WithConv (A →ₐ[k] k))
    (y : TupleRing k A ι →ₐ[k] k) :
    tuplePointsEquiv (y.comp (tupleConj g).toAlgHom) = fun i => g * tuplePointsEquiv y i * g⁻¹ := by
  funext i
  apply WithConv.ofConv_injective
  rw [← comp_conjAlgEquiv]
  ext a
  simp

namespace TupleConj

/-- `G(k)` acts on the `k`-points of `G^ι` by simultaneous conjugation:
`g • y = y ∘ tupleConj g`, i.e. `(g • y)ᵢ = g yᵢ g⁻¹`. -/
noncomputable scoped instance mulActionPoints :
    MulAction (WithConv (A →ₐ[k] k)) (TupleRing k A ι →ₐ[k] k) where
  smul g y := y.comp (tupleConj g).toAlgHom
  one_smul y := AlgHom.ext fun b => congrArg y (tupleConj_one_apply b)
  mul_smul g h y := AlgHom.ext fun b => congrArg y (tupleConj_mul_apply g h b)

/-- `G(k)` acts on the coordinate ring `A^{⊗ι}` by `g • b = tupleConj g⁻¹ b`, so that
`(g • b)(y) = b(g⁻¹ • y)` (`apply_smul_tupleRing`). -/
noncomputable scoped instance mulSemiringAction :
    MulSemiringAction (WithConv (A →ₐ[k] k)) (TupleRing k A ι) where
  smul g b := tupleConj g⁻¹ b
  one_smul b := by change tupleConj 1⁻¹ b = b; rw [inv_one, tupleConj_one_apply]
  mul_smul g h b := by
    change tupleConj (g * h)⁻¹ b = tupleConj g⁻¹ (tupleConj h⁻¹ b)
    rw [mul_inv_rev, tupleConj_mul_apply]
  smul_zero g := map_zero (tupleConj g⁻¹)
  smul_add g := map_add (tupleConj g⁻¹)
  smul_one g := map_one (tupleConj g⁻¹)
  smul_mul g := map_mul (tupleConj g⁻¹)

scoped instance smulCommClass :
    SMulCommClass (WithConv (A →ₐ[k] k)) k (TupleRing k A ι) where
  smul_comm g c b := map_smul (tupleConj g⁻¹) c b

lemma tupleConj_smul_points_def (g : WithConv (A →ₐ[k] k)) (y : TupleRing k A ι →ₐ[k] k) :
    g • y = y.comp (tupleConj g).toAlgHom := rfl

lemma tupleConj_smul_ring_def (g : WithConv (A →ₐ[k] k)) (b : TupleRing k A ι) :
    g • b = tupleConj g⁻¹ b := rfl

@[simp]
lemma tuplePointsEquiv_smul (g : WithConv (A →ₐ[k] k)) (y : TupleRing k A ι →ₐ[k] k) :
    tuplePointsEquiv (g • y) = fun i => g * tuplePointsEquiv y i * g⁻¹ :=
  tuplePointsEquiv_comp_tupleConj g y

/-- Evaluating a translated function: `y (g • b) = (g⁻¹ • y) b`. -/
lemma apply_smul_tupleRing (g : WithConv (A →ₐ[k] k)) (y : TupleRing k A ι →ₐ[k] k)
    (b : TupleRing k A ι) : y (g • b) = (g⁻¹ • y) b := rfl

end TupleConj

end Conj

/-! ### Points of a closed subgroup `Hⁿ ≤ Gⁿ` -/

section ClosedSubgroup

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] (I_H : Ideal A)
  [I_H.IsHopfIdeal k] {n : Type} [Fintype n] [DecidableEq n]

/-- The quotient bialgebra map `A → A ⧸ I_H` is the quotient algebra map. -/
lemma coe_mkBialgHom_eq_mkₐ :
    (Bialgebra.Quotient.mkBialgHom (R := k) I_H : A →ₐ[k] A ⧸ I_H) = Ideal.Quotient.mkₐ k I_H :=
  AlgHom.ext fun _ => rfl

omit [I_H.IsHopfIdeal k] in
/-- The inclusion `Hⁿ(k) ↪ Gⁿ(k)` is injective. -/
lemma comp_tupleMap_mkₐ_injective :
    Function.Injective fun y : TupleRing k (A ⧸ I_H) n →ₐ[k] k =>
      y.comp (tupleMap (Ideal.Quotient.mkₐ k I_H)) := by
  intro y y' h
  apply (tuplePointsEquiv (k := k)).injective
  funext i
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun a => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have := AlgHom.congr_fun h (tupleSingle i a)
  simpa using this

/-- Entries of `ι ∘ y` are the images of the entries of `y` under `H(k) → G(k)`. -/
lemma tuplePointsEquiv_comp_tupleMap_mk [IsAlgClosed k] (y : TupleRing k (A ⧸ I_H) n →ₐ[k] k) :
    tuplePointsEquiv (y.comp (tupleMap
        (Bialgebra.Quotient.mkBialgHom (R := k) I_H : A →ₐ[k] A ⧸ I_H))) =
      fun i => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_H)
        (tuplePointsEquiv y i) := by
  funext i
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun a => ?_
  rw [tuplePointsEquiv_apply, AlgHom.comp_apply, tupleMap_single]
  rfl

end ClosedSubgroup

end GroupScheme

end AlgebraicGeometry


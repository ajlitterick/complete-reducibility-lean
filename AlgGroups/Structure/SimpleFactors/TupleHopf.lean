/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.GIT.Tuples

/-!
# The Hopf algebra of `G^ι`

For a commutative Hopf algebra `A` over `k` (the coordinate ring of an affine group `G = Spec A`)
and a finite index type `ι`, the tensor power `TupleRing k A ι = ⨂[k] (_ : ι), A` is the coordinate
ring of `G^ι`. This file puts the product Hopf algebra structure on it:

* `tupleComul`, `tupleCounit`, `tupleAntipode` (the algebra maps determined on the coordinate
  inclusions `tupleSingle i` by `Δ`, `ε`, `S` of `A`), and the instance
  `instHopfAlgebraTupleRing` (built with `Bialgebra.ofAlgHom` and `HopfAlgebra.ofAlgHom`; all
  axioms are checked on the generators `tupleSingle i a`);
* `tupleSingleBialgHom i : A →ₐc[k] TupleRing k A ι` (the comorphism of the `i`-th projection
  `G^ι → G`);
* `tuplePointsMulEquiv : WithConv (TupleRing k A ι →ₐ[k] k) ≃* (ι → WithConv (A →ₐ[k] k))`:
  the group of `k`-points of `G^ι` is the direct product of `ι` copies of `G(k)`.
-/

open scoped TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section TupleHopf

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "T" => TupleRing k A ι

/-- The comultiplication of `A^{⊗ι}`: `tupleSingle i a ↦ (tupleSingle i ⊗ tupleSingle i) (Δ a)`. -/
noncomputable def tupleComul : T →ₐ[k] T ⊗[k] T :=
  tupleLift fun i => (Algebra.TensorProduct.map (tupleSingle i) (tupleSingle i)).comp
    (Bialgebra.comulAlgHom k A)

/-- The counit of `A^{⊗ι}`: `tupleSingle i a ↦ ε a`. -/
noncomputable def tupleCounit : T →ₐ[k] k :=
  tupleLift fun _ => Bialgebra.counitAlgHom k A

lemma tupleComul_comp_single (i : ι) :
    (tupleComul (k := k) (A := A) (ι := ι)).comp (tupleSingle i) =
      (Algebra.TensorProduct.map (tupleSingle i) (tupleSingle i)).comp
        (Bialgebra.comulAlgHom k A) :=
  AlgHom.ext fun a => tupleLift_single _ i a

lemma tupleCounit_comp_single (i : ι) :
    (tupleCounit (k := k) (A := A) (ι := ι)).comp (tupleSingle i) = Bialgebra.counitAlgHom k A :=
  AlgHom.ext fun a => tupleLift_single _ i a

section AlgLemmas

variable {R : Type u} [CommRing R] {M N P M' N' P' : Type u}
  [CommRing M] [CommRing N] [CommRing P] [CommRing M'] [CommRing N'] [CommRing P']
  [Algebra R M] [Algebra R N] [Algebra R P] [Algebra R M'] [Algebra R N'] [Algebra R P']

lemma assoc_comp_map_map (f : M →ₐ[R] M') (g : N →ₐ[R] N') (h : P →ₐ[R] P') :
    (Algebra.TensorProduct.assoc R R R M' N' P').toAlgHom.comp
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) h) =
      (Algebra.TensorProduct.map f (Algebra.TensorProduct.map g h)).comp
        (Algebra.TensorProduct.assoc R R R M N P).toAlgHom := by
  ext <;> simp [Algebra.TensorProduct.one_def]

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B']

lemma lift_comp_map_comm (f : M' →ₐ[R] B) (g : N' →ₐ[R] B) (u : M →ₐ[R] M') (v : N →ₐ[R] N') :
    (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp
        (Algebra.TensorProduct.map u v) =
      Algebra.TensorProduct.lift (f.comp u) (g.comp v) fun _ _ => Commute.all _ _ := by
  ext <;> simp

lemma comp_lift_comm (h : B →ₐ[R] B') (f : M →ₐ[R] B) (g : N →ₐ[R] B) :
    h.comp (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _) =
      Algebra.TensorProduct.lift (h.comp f) (h.comp g) fun _ _ => Commute.all _ _ := by
  ext <;> simp

lemma lift_eq_lmul'_comp_map (f : M →ₐ[R] B) (g : N →ₐ[R] B) :
    Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) =
      (Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map f g) := by
  ext <;> simp

end AlgLemmas

lemma comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (.id k A)).comp
          (Bialgebra.comulAlgHom k A)) =
      (Algebra.TensorProduct.map (.id k A) (Bialgebra.comulAlgHom k A)).comp
        (Bialgebra.comulAlgHom k A) :=
  AlgHom.toLinearMap_injective Coalgebra.coassoc


lemma counitAlgHom_rTensor :
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (.id k A)).comp
        (Bialgebra.comulAlgHom k A) = (Algebra.TensorProduct.lid k A).symm :=
  AlgHom.toLinearMap_injective Coalgebra.rTensor_counit_comp_comul

lemma counitAlgHom_lTensor :
    (Algebra.TensorProduct.map (.id k A) (Bialgebra.counitAlgHom k A)).comp
        (Bialgebra.comulAlgHom k A) = (Algebra.TensorProduct.rid k k A).symm :=
  AlgHom.toLinearMap_injective Coalgebra.lTensor_counit_comp_comul

theorem tupleComul_coassoc :
    (Algebra.TensorProduct.assoc k k k T T T).toAlgHom.comp
        ((Algebra.TensorProduct.map (tupleComul (k := k) (A := A) (ι := ι)) (.id k T)).comp
          tupleComul) =
      (Algebra.TensorProduct.map (.id k T) tupleComul).comp tupleComul := by
  refine @tupleHom_ext k _ A _ _ ι _ _ (T ⊗[k] (T ⊗[k] T)) _ _ _ _ fun i => ?_
  set s := tupleSingle (k := k) (A := A) (ι := ι) i
  have h1 : (Algebra.TensorProduct.map tupleComul (.id k T)).comp
      (Algebra.TensorProduct.map s s) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map s s) s).comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (.id k A)) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      tupleComul_comp_single, AlgHom.id_comp, AlgHom.comp_id]
  have h2 : (Algebra.TensorProduct.map (.id k T) tupleComul).comp
      (Algebra.TensorProduct.map s s) =
      (Algebra.TensorProduct.map s (Algebra.TensorProduct.map s s)).comp
        (Algebra.TensorProduct.map (.id k A) (Bialgebra.comulAlgHom k A)) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      tupleComul_comp_single, AlgHom.id_comp, AlgHom.comp_id]
  have key : tupleComul.comp s = (Algebra.TensorProduct.map s s).comp (Bialgebra.comulAlgHom k A) :=
    tupleComul_comp_single i
  rw [AlgHom.comp_assoc, AlgHom.comp_assoc, key, AlgHom.comp_assoc, key,
    ← AlgHom.comp_assoc _ (Algebra.TensorProduct.map s s), h1,
    ← AlgHom.comp_assoc _ (Algebra.TensorProduct.map s s), h2,
    ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, assoc_comp_map_map, AlgHom.comp_assoc,
    AlgHom.comp_assoc, comulAlgHom_coassoc, AlgHom.comp_assoc]

theorem tupleComul_rTensor :
    (Algebra.TensorProduct.map (tupleCounit (k := k) (A := A) (ι := ι)) (.id k T)).comp
        tupleComul = (Algebra.TensorProduct.lid k T).symm := by
  apply tupleHom_ext
  intro i
  set s := tupleSingle (k := k) (A := A) (ι := ι) i
  have h1 : (Algebra.TensorProduct.map tupleCounit (.id k T)).comp
      (Algebra.TensorProduct.map s s) =
      (Algebra.TensorProduct.map (.id k k) s).comp
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (.id k A)) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      tupleCounit_comp_single]
    simp only [AlgHom.id_comp, AlgHom.comp_id]
  rw [AlgHom.comp_assoc, tupleComul_comp_single, ← AlgHom.comp_assoc, h1, AlgHom.comp_assoc,
    counitAlgHom_rTensor]
  ext a
  simp [s]

theorem tupleComul_lTensor :
    (Algebra.TensorProduct.map (.id k T) (tupleCounit (k := k) (A := A) (ι := ι))).comp
        tupleComul = (Algebra.TensorProduct.rid k k T).symm := by
  apply tupleHom_ext
  intro i
  set s := tupleSingle (k := k) (A := A) (ι := ι) i
  have h1 : (Algebra.TensorProduct.map (.id k T) tupleCounit).comp
      (Algebra.TensorProduct.map s s) =
      (Algebra.TensorProduct.map s (.id k k)).comp
        (Algebra.TensorProduct.map (.id k A) (Bialgebra.counitAlgHom k A)) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      tupleCounit_comp_single]
    simp only [AlgHom.id_comp, AlgHom.comp_id]
  rw [AlgHom.comp_assoc, tupleComul_comp_single, ← AlgHom.comp_assoc, h1, AlgHom.comp_assoc,
    counitAlgHom_lTensor]
  ext a
  simp [s]

/-- The product bialgebra structure on `A^{⊗ι}` (coordinate ring of `G^ι`). -/
noncomputable instance instBialgebraTupleRing : Bialgebra k T :=
  Bialgebra.ofAlgHom tupleComul tupleCounit tupleComul_coassoc tupleComul_rTensor
    tupleComul_lTensor

lemma comulAlgHom_tupleRing :
    Bialgebra.comulAlgHom k T = tupleComul (k := k) (A := A) (ι := ι) := rfl

lemma counitAlgHom_tupleRing :
    Bialgebra.counitAlgHom k T = tupleCounit (k := k) (A := A) (ι := ι) := rfl

/-- The coordinate inclusion `tupleSingle i` as a bialgebra map: the comorphism of the `i`-th
projection `G^ι → G`. -/
noncomputable def tupleSingleBialgHom (i : ι) : A →ₐc[k] T :=
  BialgHom.ofAlgHom (tupleSingle i) (tupleCounit_comp_single i) (tupleComul_comp_single i).symm

@[simp]
lemma tupleSingleBialgHom_toAlgHom (i : ι) :
    (tupleSingleBialgHom (k := k) (A := A) (ι := ι) i : A →ₐ[k] T) = tupleSingle i := rfl

@[simp]
lemma tupleSingleBialgHom_apply (i : ι) (a : A) :
    tupleSingleBialgHom (k := k) (A := A) (ι := ι) i a = tupleSingle i a := rfl

/-- The antipode of `A^{⊗ι}`: `S^{⊗ι}`. -/
noncomputable def tupleAntipode : T →ₐ[k] T := tupleMap (HopfAlgebra.antipodeAlgHom k A)

/-- The product Hopf algebra structure on `A^{⊗ι}`. -/
noncomputable instance instHopfAlgebraTupleRing : HopfAlgebra k T := by
  refine HopfAlgebra.ofAlgHom tupleAntipode ?_ ?_
  · refine tupleHom_ext fun i => ?_
    rw [AlgHom.comp_assoc, comulAlgHom_tupleRing, tupleComul_comp_single, ← AlgHom.comp_assoc,
      lift_comp_map_comm, AlgHom.comp_assoc, counitAlgHom_tupleRing, tupleCounit_comp_single]
    have hS : tupleAntipode.comp (tupleSingle i) =
        (tupleSingle i).comp (HopfAlgebra.antipodeAlgHom k A) :=
      AlgHom.ext fun a => tupleMap_single _ i a
    have hl : Algebra.TensorProduct.lift ((tupleSingle i).comp (HopfAlgebra.antipodeAlgHom k A))
        (tupleSingle i) (fun _ _ => Commute.all _ _) = (tupleSingle (k := k) (ι := ι) i).comp
          (Algebra.TensorProduct.lift (HopfAlgebra.antipodeAlgHom k A) (.id k A)
            fun _ _ => Commute.all _ _) := by
      ext <;> simp
    rw [hS, AlgHom.id_comp, hl, AlgHom.comp_assoc, lift_eq_lmul'_comp_map]
    have h := congrArg WithConv.ofConv (AlgHom.antipode_id_cancel (R := k) (A := A))
    rw [AlgHom.convMul_def, AlgHom.convOne_def] at h
    simp only at h
    rw [AlgHom.comp_assoc, h, ← AlgHom.comp_assoc]
    congr 1
    exact Subsingleton.elim _ _
  · refine tupleHom_ext fun i => ?_
    rw [AlgHom.comp_assoc, comulAlgHom_tupleRing, tupleComul_comp_single, ← AlgHom.comp_assoc,
      lift_comp_map_comm, AlgHom.comp_assoc, counitAlgHom_tupleRing, tupleCounit_comp_single]
    have hS : tupleAntipode.comp (tupleSingle i) =
        (tupleSingle i).comp (HopfAlgebra.antipodeAlgHom k A) :=
      AlgHom.ext fun a => tupleMap_single _ i a
    have hl : Algebra.TensorProduct.lift (tupleSingle i)
        ((tupleSingle i).comp (HopfAlgebra.antipodeAlgHom k A)) (fun _ _ => Commute.all _ _) =
          (tupleSingle (k := k) (ι := ι) i).comp
          (Algebra.TensorProduct.lift (.id k A) (HopfAlgebra.antipodeAlgHom k A)
            fun _ _ => Commute.all _ _) := by
      ext <;> simp
    rw [hS, AlgHom.id_comp, hl, AlgHom.comp_assoc, lift_eq_lmul'_comp_map]
    have h := congrArg WithConv.ofConv (AlgHom.id_antipode_cancel (R := k) (A := A))
    rw [AlgHom.convMul_def, AlgHom.convOne_def] at h
    simp only at h
    rw [AlgHom.comp_assoc, h, ← AlgHom.comp_assoc]
    congr 1
    exact Subsingleton.elim _ _


@[simp]
lemma tupleAntipode_single (i : ι) (a : A) :
    tupleAntipode (k := k) (A := A) (ι := ι) (tupleSingle i a) =
      tupleSingle i (HopfAlgebra.antipode k a) :=
  tupleMap_single _ i a

/-- The `k`-points of `G^ι` form the direct product of `ι` copies of `G(k)`. -/
noncomputable def tuplePointsMulEquiv :
    WithConv (T →ₐ[k] k) ≃* (ι → WithConv (A →ₐ[k] k)) where
  toEquiv := (WithConv.equiv _).trans tuplePointsEquiv
  map_mul' x y := funext fun i => WithConv.ofConv_injective
    (AlgHom.convMul_comp_bialgHom_distrib x y (tupleSingleBialgHom i))

@[simp]
lemma tuplePointsMulEquiv_apply (y : WithConv (T →ₐ[k] k)) (i : ι) (a : A) :
    (tuplePointsMulEquiv y i).ofConv a = y.ofConv (tupleSingle i a) := rfl

@[simp]
lemma tuplePointsMulEquiv_symm_single (f : ι → WithConv (A →ₐ[k] k)) (i : ι) (a : A) :
    ((tuplePointsMulEquiv (k := k) (A := A) (ι := ι)).symm f).ofConv (tupleSingle i a) =
      (f i).ofConv a :=
  tupleLift_single _ i a

/-- `A^{⊗ι}` is finitely generated when `A` is. -/
instance instFiniteTypeTupleRing [Algebra.FiniteType k A] : Algebra.FiniteType k T := by
  classical
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  refine ⟨⟨Finset.univ.biUnion fun i => t.image (tupleSingle i), ?_⟩⟩
  set S := Algebra.adjoin k ((Finset.univ.biUnion fun i => t.image (tupleSingle (k := k)
    (A := A) (ι := ι) i) : Finset T) : Set T)
  have hrange : ∀ i, (tupleSingle (k := k) (A := A) (ι := ι) i).range ≤ S := by
    intro i
    rw [← Algebra.map_top, ← ht, AlgHom.map_adjoin]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨a, ha, rfl⟩
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Finset.coe_image, Set.mem_iUnion, Set.mem_image]
    exact ⟨i, a, ha, rfl⟩
  have hid : S.val.comp (tupleLift fun i => (tupleSingle i).codRestrict S
      fun a => hrange i ⟨a, rfl⟩) = AlgHom.id k T :=
    tupleHom_ext fun i => AlgHom.ext fun a => by simp
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← AlgHom.id_apply (R := k) x, ← hid]
  exact Subtype.property _

end TupleHopf

end GroupScheme

end AlgebraicGeometry

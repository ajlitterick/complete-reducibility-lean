/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.Weights.SmallModules
import CompleteReducibility.SerreRankBound.Support.RootData

/-!
# Labels of the roots of a reductive group

Let `G = Spec A` be connected reductive over an algebraically closed field `k`, with maximal torus `T = Spec (A ⧸ I)`.

* `IsLabelled b a D`: the simple roots of the base `b` are `a 0, …, a (r - 1)`, and their Cartan matrix is the matrix of `D`. `IsLabelled.lab`: the labels of a character of `T`.
* `isLabelled_of_cartanMatrix`: the labelling of a base with a given Cartan matrix.
* `SerreBound.root_induction`: induction over the roots by reflections in simple roots.
* `SerreBound.mem_rootList`: the labels of the roots are the elements of the list of a `RootList`.
* `SerreBound.cw`: the fundamental coweights, up to a multiple. `SerreBound.d_mul_apply`: a functional in terms of its values on the simple roots.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme

open IntVector

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-! ### Labels -/

/-- The simple roots are `a 0, …, a (r - 1)`, and their Cartan matrix is the matrix of `D`. -/
structure IsLabelled {r : ℕ} (b : (reductiveRootDatum I hred hT).Base) (a : Fin r → rootSet I hT.isTorus) (D : Dat) : Prop where
  supp : ∀ i, i ∈ b.support ↔ ∃ t, a t = i
  inj : Function.Injective a
  cartan : ∀ s t, cor hred hT (a t).1 (a s).1 = D.cart r s t

namespace IsLabelled

variable {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}

variable (hred hT a) in
/-- The labels of a weight. -/
noncomputable def lab : CharLattice k I →+ (Fin r → ℤ) := AddMonoidHom.mk' (fun x t => cor hred hT (a t).1 x) fun x y => funext fun _ => map_add _ x y

variable (h : IsLabelled b a D)
include h

theorem lab_simple (t : Fin r) : lab hred hT a (a t).1 = D.cart r t := funext fun s => h.cartan t s

theorem lab_injective (hss : IsSemisimpleGroup I hred hT) : Function.Injective (lab hred hT a) := (injective_iff_map_eq_zero _).2 fun x hx =>
  eq_zero_of_labels_of_isSemisimple (b := b) hss fun i hi => by
    obtain ⟨t, rfl⟩ := (h.supp i).1 hi
    exact congrFun hx t

end IsLabelled

namespace SerreRankBound

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The labelling of a base with a given Cartan matrix. -/
theorem isLabelled_of_cartanMatrix {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    {hred : IsReductive k (Spec[k] A)} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hT : IsMaxTorusIdeal k A I}
    {t : SimpleDynkinType} {b : (reductiveRootDatum I hred hT).Base} {ε : Fin t.rank ≃ b.support} (hε : b.cartanMatrix.submatrix ε ε = t.cartanMatrix)
    {D : IntVector.Dat} (hC : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) : IsLabelled b (fun i => (ε i).1) D := by
  have := finite_rootSet_subtype I hT
  refine ⟨fun i => ⟨fun hi => ⟨ε.symm ⟨i, hi⟩, by simp⟩, ?_⟩, fun _ _ h => ε.injective (Subtype.ext h), fun s t' => ?_⟩
  · rintro ⟨t', rfl⟩; exact (ε t').2
  · have h1 := congrFun (congrFun hε s) t'
    rw [Matrix.submatrix_apply, RootPairing.Base.cartanMatrix_eq_pairing] at h1
    rw [← hC]; exact h1

theorem cartE6 (i j : Fin SimpleDynkinType.E6.rank) : SimpleDynkinType.E6.cartanMatrix i j = IntVector.datE6.cart SimpleDynkinType.E6.rank i j :=
  (show ∀ i j : Fin 6, CartanMatrix.E 6 i j = IntVector.datE6.cart 6 i j by intro i j; fin_cases i <;> fin_cases j <;> rfl) i j

theorem cartE7 (i j : Fin SimpleDynkinType.E7.rank) : SimpleDynkinType.E7.cartanMatrix i j = IntVector.datE7.cart SimpleDynkinType.E7.rank i j :=
  (show ∀ i j : Fin 7, CartanMatrix.E 7 i j = IntVector.datE7.cart 7 i j by intro i j; fin_cases i <;> fin_cases j <;> rfl) i j

theorem cartE8 (i j : Fin SimpleDynkinType.E8.rank) : SimpleDynkinType.E8.cartanMatrix i j = IntVector.datE8.cart SimpleDynkinType.E8.rank i j :=
  (show ∀ i j : Fin 8, CartanMatrix.E 8 i j = IntVector.datE8.cart 8 i j by intro i j; fin_cases i <;> fin_cases j <;> rfl) i j

namespace SerreBound

section Generic
open IntVector Dat IsLabelled
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}

/-- Induction over the roots by reflections in simple roots. -/
theorem root_induction (h : IsLabelled b a D) {P : CharLattice k I → Prop} (h0 : ∀ i, P (a i).1)
    (h1 : ∀ β ∈ rootSet I hT.isTorus, P β → ∀ i, P (β - cor hred hT (a i).1 β • (a i).1)) (β : rootSet I hT.isTorus) : P β.1 := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have h2 : ∀ (i : Fin r) (β : rootSet I hT.isTorus), ((reductiveRootDatum I hred hT).reflectionPerm (a i) β).1 = β.1 - cor hred hT (a i).1 β.1 • (a i).1 := fun i β =>
    ((reductiveRootDatum I hred hT).root_reflectionPerm (a i) β).trans ((reductiveRootDatum I hred hT).reflection_apply (a i) _)
  refine b.induction_reflect β (p := fun β => P β.1 ∧ P (-β.1)) (fun i hi => ?_) (fun i hi => ?_) (fun i j hi hj => ?_) |>.1
  · have e : ((reductiveRootDatum I hred hT).reflectionPerm i i).1 = -i.1 :=
      ((reductiveRootDatum I hred hT).root_reflectionPerm i i).trans ((reductiveRootDatum I hred hT).reflection_apply_self i)
    simp only [e, neg_neg]; exact hi.symm
  · obtain ⟨t, rfl⟩ := (h.supp i).1 hi
    refine ⟨h0 t, ?_⟩
    have := h1 _ (a t).2 (h0 t) t
    rwa [cor_self hred hT (a t).2, two_zsmul, sub_add_cancel_left] at this
  · obtain ⟨t, rfl⟩ := (h.supp j).1 hj
    refine ⟨by rw [h2]; exact h1 _ i.2 hi.1 t, ?_⟩
    have := h1 _ (neg_mem_rootSet I hred hT i.2) hi.2 t
    rw [h2]
    rwa [map_neg, neg_smul, show -i.1 - -(cor hred hT (a t).1 i.1 • (a t).1) = -(i.1 - cor hred hT (a t).1 i.1 • (a t).1) by abel] at this

variable (hred hT a D) in
/-- `d` times the fundamental coweight `ω_j`. -/
noncomputable def cw (j : Fin r) : CharLattice k I →+ ℤ :=
  AddMonoidHom.mk' (fun x => ∑ t, lab hred hT a x t * D.G r t j) fun x y => by
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cw_eq (j : Fin r) (x : CharLattice k I) : cw hred hT a D j x = cf D r j (List.ofFn (lab hred hT a x)) := by
  rw [cf, vec_ofFn]; rfl

theorem cw_simple (h : IsLabelled b a D) (hD : D.Valid r) (j i : Fin r) : cw hred hT a D j (a i).1 = if i = j then (D.d : ℤ) else 0 := by
  rw [← hD.MG]
  change ∑ t, lab hred hT a (a i).1 t * D.G r t j = _
  rw [h.lab_simple]

theorem mem_rootList (h : IsLabelled b a D) {L : List (List ℤ)} {N : ℕ} (hL : RootList D r L N) (β : rootSet I hT.isTorus) :
    List.ofFn (lab hred hT a β.1) ∈ L := by
  refine root_induction h (P := fun x => List.ofFn (lab hred hT a x) ∈ L) (fun i => ?_) (fun β _ hβ i => ?_) β
  · rw [h.lab_simple]; exact hL.simple i
  · have := hL.refl _ hβ i
    rw [vec_ofFn] at this
    rwa [map_sub, map_zsmul, h.lab_simple]

/-- A functional in terms of its values on the simple roots. -/
theorem d_mul_apply (h : IsLabelled b a D) (hD : D.Valid r) (y : CharLattice k I →+ ℤ) (β : rootSet I hT.isTorus) :
    (D.d : ℤ) * y β.1 = ∑ j, cw hred hT a D j β.1 * y (a j).1 := by
  have h0 : ∀ i, (D.d : ℤ) * y (a i).1 = ∑ j, cw hred hT a D j (a i).1 * y (a j).1 := fun i => by
    simp only [cw_simple h hD, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine root_induction h (P := fun x => (D.d : ℤ) * y x = ∑ j, cw hred hT a D j x * y (a j).1) h0 (fun β _ hβ i => ?_) β
  simp only [map_sub, map_zsmul, sub_mul, Finset.sum_sub_distrib, smul_eq_mul, mul_sub, hβ]
  rw [mul_left_comm, h0, Finset.mul_sum]
  simp only [mul_assoc]

end Generic

end SerreBound
end SerreRankBound
end GroupScheme
end AlgebraicGeometry

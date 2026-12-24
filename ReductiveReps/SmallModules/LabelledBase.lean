/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.SimplyConnected
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.SmallModules.RootData
import ReductiveReps.Weights.ShortRootModule

/-!
# Labels of weights for a numbered base

Let `G = Spec A` be connected reductive over an algebraically closed field, with maximal torus `T = Spec (A ⧸ I)`.

* `IsLabelled b a D`: the simple roots of the base `b` are `a 0, …, a (r - 1)`, and their Cartan matrix is the matrix of the data `D : IntVector.Dat`.
* `IsOfDynkinType.exists_isLabelled`: a group of simple type has such a base.
* `IsLabelled.lab`: the labels of a character of `T`; `IsLabelled.lab_injective`: they determine the character if `G` is semisimple.
-/

universe u

open CategoryTheory AlgebraicGeometry ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

open IntVector

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- The simple roots are `a 0, …, a (r - 1)`, and their Cartan matrix is the matrix of `D`. -/
structure IsLabelled {r : ℕ} (b : (reductiveRootDatum I hred hT).Base) (a : Fin r → rootSet I hT.isTorus) (D : Dat) : Prop where
  supp : ∀ i, i ∈ b.support ↔ ∃ t, a t = i
  inj : Function.Injective a
  cartan : ∀ s t, cor hred hT (a t).1 (a s).1 = D.cart r s t

/-- The base of a group of simple type, with the numbering of the simple roots. -/
theorem IsOfDynkinType.exists_isLabelled {t : SimpleDynkinType} (h : IsOfDynkinType I hred hT t) {D : Dat} (hC : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (a : Fin t.rank → rootSet I hT.isTorus), IsLabelled b a D := by
  have := finite_rootSet_subtype I hT
  obtain ⟨b, e, he⟩ := h
  refine ⟨b, fun t => (e t).1, fun i => ⟨fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩, ?_⟩, fun _ _ h => e.injective (Subtype.ext h), fun s t => ?_⟩
  · rintro ⟨t, rfl⟩; exact (e t).2
  · have h1 := congrFun (congrFun he s) t
    rw [Matrix.submatrix_apply, RootPairing.Base.cartanMatrix_eq_pairing] at h1
    rw [← hC]; exact h1

namespace IsLabelled

variable {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}

variable (hred hT a) in
/-- The labels of a weight. -/
noncomputable def lab : CharLattice k I →+ (Fin r → ℤ) := AddMonoidHom.mk' (fun x t => cor hred hT (a t).1 x) fun x y => funext fun _ => map_add _ x y

theorem lab_apply (x : CharLattice k I) (t : Fin r) : lab hred hT a x t = cor hred hT (a t).1 x := rfl

variable (h : IsLabelled b a D)

include h

theorem mem (t : Fin r) : a t ∈ b.support := (h.supp _).2 ⟨t, rfl⟩

theorem lab_simple (t : Fin r) : lab hred hT a (a t).1 = D.cart r t := funext fun s => h.cartan t s

theorem lab_injective (hss : IsSemisimpleGroup I hred hT) : Function.Injective (lab hred hT a) := (injective_iff_map_eq_zero _).2 fun x hx =>
  eq_zero_of_labels_of_isSemisimple (b := b) hss fun i hi => by
    obtain ⟨t, rfl⟩ := (h.supp i).1 hi
    exact congrFun hx t

end IsLabelled
end GroupScheme
end AlgebraicGeometry

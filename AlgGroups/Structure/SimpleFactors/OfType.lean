/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.SimplyConnected
import AlgGroups.Structure.Subgroups.SubgroupRankBound

/-!
# The simple factors of a group of Dynkin type `t`

`IsOfDynkinType` says that some base of the root datum has Cartan matrix `t.cartanMatrix`. If `t` is
canonical, the Dynkin diagram is connected and:

* `compDynkinType_eq_of_cartanMatrix`: the type of every component of the diagram is `t`;
* `IsOfDynkinType.exists_base_simpleFactorType_eq`: for a suitable base, every simple factor has type
  `t`, and there is at least one simple factor.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry
namespace GroupScheme

section RootDatum

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} [P.IsCrystallographic]

/-- If the Cartan matrix of `b` is that of a canonical type, the Dynkin diagram of `b` is connected. -/
theorem subsingleton_component_of_cartanMatrix
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} [P.IsCrystallographic]
    (b : P.Base) {t : SimpleDynkinType} (ht : t.IsCanonical) (e : Fin t.rank ≃ b.support)
    (he : b.cartanMatrix.submatrix e e = t.cartanMatrix) : Subsingleton (Component b) := by
  have hconn : ∀ i j : b.support, cartanRel b i j := by
    intro i j
    have h := (Matrix.isIndecomposable_iff_reflTransGen _).1 (SimpleDynkinType.isIndecomposable_cartanMatrix ht) (e.symm i) (e.symm j)
    have h2 : ∀ {x y}, Relation.ReflTransGen (fun i j => t.cartanMatrix i j ≠ 0) x y →
        cartanRel b (e x) (e y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hac ih => rw [← he] at hac; exact ih.tail hac
    simpa using h2 h
  refine ⟨fun C D => ?_⟩
  obtain ⟨i, rfl⟩ := Quotient.exists_rep C
  obtain ⟨j, rfl⟩ := Quotient.exists_rep D
  exact Quotient.sound (hconn i j)

/-- If the Cartan matrix of `b` is that of a canonical type `t`, every component
of the Dynkin diagram of `b` has type `t`. -/
theorem compDynkinType_eq_of_cartanMatrix (b : P.Base) {t : SimpleDynkinType} (ht : t.IsCanonical) (e : Fin t.rank ≃ b.support)
    (he : b.cartanMatrix.submatrix e e = t.cartanMatrix) (C : Component b) :
    compDynkinType b C = t := by
  have := subsingleton_component_of_cartanMatrix b ht e he
  have hall : ∀ i : b.support, Quotient.mk (cartanSetoid b) i = C := fun i => Subsingleton.elim (α := Component b) _ _
  let f : compSupport b C ≃ b.support := Equiv.subtypeUnivEquiv hall
  refine SimpleDynkinType.eq_of_cartanMatrix_submatrix_eq (compDynkinType_isCanonical b C) ht
    (((compEquiv b C).trans f).trans e.symm) ?_
  rw [← he, ← compCartan_submatrix_compEquiv b C]
  ext x y
  simp [compCartan, f]

end RootDatum

section Group

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- **The simple factors of a group of Dynkin type `t`**: for a suitable base each has type `t`, and
there is at least one. -/
theorem IsOfDynkinType.exists_base_simpleFactorType_eq {t : SimpleDynkinType}
    (h : IsOfDynkinType I hred hT t) (ht : t.IsCanonical) :
    ∃ b : (reductiveRootDatum I hred hT).Base, Nonempty (GroupRootComponent I hred hT) ∧
      ∀ C : GroupRootComponent I hred hT, simpleFactorType I hred hT b C = t := by
  have := finite_rootSet_subtype I hT
  obtain ⟨b, e, he⟩ := h
  refine ⟨b, ⟨rootComp _ (e ⟨0, SimpleDynkinType.rank_pos_of_isCanonical ht⟩).1⟩, fun C => ?_⟩
  obtain ⟨D, hD⟩ := exists_simpleFactorType_eq_compDynkinType I hred hT b C
  rw [hD]
  exact compDynkinType_eq_of_cartanMatrix b ht e he D

end Group

end GroupScheme
end AlgebraicGeometry

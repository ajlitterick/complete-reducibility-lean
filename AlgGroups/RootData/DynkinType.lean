/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType
import AlgGroups.RootData.DynkinClassification

/-!
# Bridge to Mathlib's `CartanMatrix.DynkinType`

We relate our `SimpleDynkinType` (restricted to canonical types) to Mathlib's
`CartanMatrix.DynkinType`, and restate the classification of indecomposable finite-type Cartan
matrices (Bourbaki, *Lie Groups and Lie Algebras*, Ch. VI, §4) in Mathlib's language:
every nonempty indecomposable finite-type Cartan matrix `Matrix.HasDynkinType`, with a unique type.

The Cartan matrices agree up to reindexing; for `D_n` the reindexing is `Fin.revPerm`, since our
`SimpleDynkinType.cartanMatrix` uses Bourbaki's node order (`CartanMatrix.D_eq_submatrix_rev`).
-/

open Matrix CartanMatrix

namespace AlgebraicGeometry
namespace GroupScheme
namespace SimpleDynkinType

/-- The Mathlib Dynkin type corresponding to a canonical simple Dynkin type. -/
def toDynkinType : (t : SimpleDynkinType) → t.IsCanonical → DynkinType
  | A n, h => .A n h
  | B n, h => .B n h
  | C n, h => .C n h
  | D n, h => .D n h
  | G2, _ => .G₂
  | F4, _ => .F₄
  | E6, _ => .E₆
  | E7, _ => .E₇
  | E8, _ => .E₈

/-- The simple Dynkin type corresponding to a Mathlib Dynkin type. -/
def ofDynkinType : DynkinType → SimpleDynkinType
  | .A n _ => A n
  | .B n _ => B n
  | .C n _ => C n
  | .D n _ => D n
  | .E₆ => E6
  | .E₇ => E7
  | .E₈ => E8
  | .F₄ => F4
  | .G₂ => G2

lemma isCanonical_ofDynkinType (t : DynkinType) : (ofDynkinType t).IsCanonical := by
  cases t <;> trivial

@[simp] lemma toDynkinType_ofDynkinType (t : DynkinType) :
    toDynkinType (ofDynkinType t) (isCanonical_ofDynkinType t) = t := by
  cases t <;> rfl

lemma ofDynkinType_toDynkinType (t : SimpleDynkinType) (h : t.IsCanonical) :
    ofDynkinType (toDynkinType t h) = t := by
  cases t <;> rfl

lemma rank_toDynkinType (t : SimpleDynkinType) (h : t.IsCanonical) :
    (toDynkinType t h).rank = t.rank := by
  cases t <;> rfl

lemma rank_ofDynkinType (t : DynkinType) : (ofDynkinType t).rank = t.rank := by
  cases t <;> rfl

/-- Equivalence between canonical simple Dynkin types and Mathlib's Dynkin types. -/
def canonicalEquiv : {t : SimpleDynkinType // t.IsCanonical} ≃ DynkinType where
  toFun t := toDynkinType t.1 t.2
  invFun t := ⟨ofDynkinType t, isCanonical_ofDynkinType t⟩
  left_inv t := Subtype.ext (ofDynkinType_toDynkinType t.1 t.2)
  right_inv t := toDynkinType_ofDynkinType t

/-- Our Cartan matrix of a canonical type is, after relabelling, Mathlib's. -/
theorem isOfDynkinType_cartanMatrix (t : SimpleDynkinType) (h : t.IsCanonical) :
    t.cartanMatrix.IsOfDynkinType (toDynkinType t h) := by
  cases t with
  | D n =>
    refine ⟨Fin.revPerm, ?_⟩
    change DBourbaki n = (CartanMatrix.D n).submatrix Fin.rev Fin.rev
    rw [D_eq_submatrix_rev, submatrix_submatrix]
    ext i j; simp
  | _ => exact ⟨Equiv.refl _, rfl⟩

/-- Mathlib's Cartan matrix of `t` is, after relabelling, our Cartan matrix of `ofDynkinType t`. -/
theorem exists_cartanMatrix_eq (t : DynkinType) :
    ∃ e : Fin t.rank ≃ Fin (ofDynkinType t).rank,
      t.cartanMatrix = (ofDynkinType t).cartanMatrix.submatrix e e := by
  have := isOfDynkinType_cartanMatrix _ (isCanonical_ofDynkinType t)
  rw [toDynkinType_ofDynkinType] at this
  obtain ⟨e, he⟩ := this
  refine ⟨e.symm, ?_⟩
  rw [he]; ext i j; simp

end SimpleDynkinType

end GroupScheme
end AlgebraicGeometry

namespace Matrix.IsFiniteCartan
open AlgebraicGeometry GroupScheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}

private lemma isOfDynkinType_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (t : DynkinType) :
    M.IsOfDynkinType t ↔
      ∃ e : Fin (SimpleDynkinType.ofDynkinType t).rank ≃ ι,
        M.submatrix e e = (SimpleDynkinType.ofDynkinType t).cartanMatrix := by
  obtain ⟨f, hf⟩ := SimpleDynkinType.exists_cartanMatrix_eq t
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨(e.trans f).symm, ?_⟩
    rw [hf]; ext i j; simp
  · rintro ⟨e, he⟩
    refine ⟨e.symm.trans (f.symm), ?_⟩
    rw [hf, ← he]; ext i j; simp

/-- **Classification of Cartan matrices of finite type** (Bourbaki, *Lie Groups and Lie Algebras*,
Ch. VI, §4), in Mathlib's language: a nonempty indecomposable finite-type Cartan matrix has a
Dynkin type. -/
theorem hasDynkinType [Nonempty ι] (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable) :
    M.HasDynkinType := by
  obtain ⟨t, ht, e, he⟩ := hM.exists_canonical_type hI
  refine ⟨SimpleDynkinType.toDynkinType t ht, ?_⟩
  rw [isOfDynkinType_iff, SimpleDynkinType.ofDynkinType_toDynkinType]
  exact ⟨e, he⟩

/-- The Dynkin type in `hasDynkinType` is unique. -/
theorem existsUnique_isOfDynkinType [Nonempty ι] (hM : M.IsFiniteCartan)
    (hI : M.IsIndecomposable) : ∃! t : DynkinType, M.IsOfDynkinType t := by
  obtain ⟨t, ht⟩ := hM.hasDynkinType hI
  refine ⟨t, ht, fun t' ht' => ?_⟩
  rw [isOfDynkinType_iff] at ht ht'
  obtain ⟨e, he⟩ := ht
  obtain ⟨e', he'⟩ := ht'
  have := hM.existsUnique_canonical_type hI
  have h1 := this.unique
    ⟨SimpleDynkinType.isCanonical_ofDynkinType t, e, he⟩
    ⟨SimpleDynkinType.isCanonical_ofDynkinType t', e', he'⟩
  have := SimpleDynkinType.canonicalEquiv.symm.injective (a₁ := t') (a₂ := t) (Subtype.ext h1.symm)
  exact this

end Matrix.IsFiniteCartan

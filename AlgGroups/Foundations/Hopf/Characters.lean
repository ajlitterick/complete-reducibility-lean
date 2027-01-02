/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.HopfPoints
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # Evaluating characters on the points of a Hopf quotient

For a Hopf ideal `I` in `A`, `CharLattice k I` is the additive group of
group-like elements of `A ⧸ I`. The definition makes sense before
assuming the subgroup is a torus. Fix a point to obtain `torusPtChar`,
or fix a character to obtain `torusVal`. For the geometric results, see
`AlgGroups.Structure.Tori.Characters`.
-/

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

variable (k) in
/-- The group of characters defined over `k` of `Spec (A ⧸ I)`, written additively.
For a split torus this gives its character lattice. -/
abbrev CharLattice (I : Ideal A) [I.IsHopfIdeal k] : Type u := Additive (GroupLike k (A ⧸ I))

variable (k) in
/-- The integral dual of `CharLattice k I`. For a torus over an algebraically closed field
use `cocharLatticeOf` and `exists_cocharLatticeOf_eq` to pass between this group and
cocharacters. The pairing is evaluation. -/
abbrev CocharLattice (I : Ideal A) [I.IsHopfIdeal k] : Type u := CharLattice k I →+ ℤ

variable (I : Ideal A) [I.IsHopfIdeal k]

/-- For a `k`-point `t` of `T = Spec (A ⧸ I)` (a `k`-point of `G` killing `I`), the evaluation
`χ ↦ χ(t)` of characters `χ ∈ X(T)` at `t`. -/
noncomputable def torusPtChar (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    Multiplicative (CharLattice k I) →* k where
  toFun m := Ideal.Quotient.liftₐ I t.ofConv ht (Additive.toMul (Multiplicative.toAdd m)).val
  map_one' := by simp
  map_mul' m n := by simp

lemma torusPtChar_ofAdd (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    (χ : CharLattice k I) :
    torusPtChar I t ht (Multiplicative.ofAdd χ) =
      Ideal.Quotient.liftₐ I t.ofConv ht (Additive.toMul χ).val := rfl

/-- `χ(s t) = χ(s) χ(t)`. -/
lemma torusPtChar_mul {s t : WithConv (A →ₐ[k] k)}
    (hs : ∀ a ∈ I, s.ofConv a = 0) (ht : ∀ a ∈ I, t.ofConv a = 0)
    (hst : ∀ a ∈ I, (s * t).ofConv a = 0) (x : Multiplicative (CharLattice k I)) :
    torusPtChar I (s * t) hst x = torusPtChar I s hs x * torusPtChar I t ht x := by
  obtain ⟨s', rfl⟩ := exists_kPointsPullHom_mk_eq I hs
  obtain ⟨t', rfl⟩ := exists_kPointsPullHom_mk_eq I ht
  have key : ∀ (u : WithConv ((A ⧸ I) →ₐ[k] k)) (v : WithConv (A →ₐ[k] k)) (hv)
      (_ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) u = v),
      torusPtChar I v hv x = u.ofConv (Additive.toMul (Multiplicative.toAdd x)).val := by
    rintro u v hv rfl
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul (Multiplicative.toAdd x)).val
    change Ideal.Quotient.liftₐ I _ hv (Additive.toMul (Multiplicative.toAdd x)).val = _
    rw [← ha]; rfl
  rw [key (s' * t') _ hst (map_mul _ _ _), key s' _ hs rfl, key t' _ ht rfl, AlgHom.convMul_apply]
  simp [(Additive.toMul (Multiplicative.toAdd x)).isGroupLikeElem_val.comul_eq_tmul_self]

variable {I}

/-- `T(k)`. -/
noncomputable def torusPts (I : Ideal A) [I.IsHopfIdeal k] : Submonoid (WithConv (A →ₐ[k] k)) := (killSubgroup (k := k) I).toSubmonoid

theorem kills_torusPts (t : torusPts (k := k) I) : ∀ a ∈ I, t.1.ofConv a = 0 := (mem_killSubgroup_iff I t.1).1 t.2

variable [IsAlgClosed k]

/-- The value of the character `μ` at the points of `T`. -/
noncomputable def torusVal (μ : CharLattice k I) : torusPts (k := k) I →* k where
  toFun t := torusPtChar I t.1 (kills_torusPts t) (Multiplicative.ofAdd μ)
  map_one' := by
    rw [torusPtChar_ofAdd]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul μ).val
    rw [← ha]
    have h1 : Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = 1 := by rw [ha]; exact (Additive.toMul μ).isGroupLikeElem_val.counit_eq_one
    exact h1
  map_mul' s t := torusPtChar_mul I _ _ _ _

omit [IsAlgClosed k] in
theorem torusVal_apply (μ : CharLattice k I) (t : torusPts (k := k) I) :
    torusVal μ t = torusPtChar I t.1 (kills_torusPts t) (Multiplicative.ofAdd μ) := rfl

omit [IsAlgClosed k] in
theorem torusVal_add [IsAlgClosed k] (μ ν : CharLattice k I) (t : torusPts (k := k) I) : torusVal (μ + ν) t = torusVal μ t * torusVal ν t := by
  rw [torusVal_apply, ofAdd_add, map_mul]; rfl

theorem torusVal_ne_zero (μ : CharLattice k I) (t : torusPts (k := k) I) : torusVal μ t ≠ 0 := fun h => by
  have h1 := torusVal_add μ (-μ) t
  rw [h, zero_mul, add_neg_cancel, torusVal_apply, ofAdd_zero, map_one] at h1
  exact one_ne_zero h1

end AlgebraicGeometry.GroupScheme

/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Coroots of a base of a simply connected root datum span a saturated sublattice

Let `P` be a root pairing over `ℤ` with a base `b`, whose coroots span the whole of `N`
(for a reductive group `G` with maximal torus `T`, `N = Y(T)` and this says `G` is simply
connected).  Then the simple coroots are a `ℤ`-basis of `N`
(`corootBasisOfSpanEqTop`), hence for every subset `J` of the base the sublattice spanned by
the coroots `α_j^∨`, `j ∈ J`, is saturated in `N` (`mem_span_coroot_of_smul_mem`) and `N` splits
as its direct sum with the span of the remaining simple coroots (`isCompl_span_coroot`).

For the Levi subgroup `L_J` this is the statement that the cocharacter lattice
`Y(T ∩ L_J') = N ∩ ℚ-span{α_j^∨ : j ∈ J}` of the derived group `L_J'` is spanned by its own coroots,
that is, `L_J'` is simply connected whenever `G` is.
-/

open Set Submodule

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- If the coroots span `N`, the simple coroots form a `ℤ`-basis of `N`. -/
noncomputable def corootBasisOfSpanEqTop (hsc : span ℤ (range P.coroot) = ⊤) :
    Module.Basis b.support ℤ N :=
  Module.Basis.mk (v := fun i : b.support => P.coroot i) b.linearIndepOn_coroot <| by
    have : range (fun i : b.support => P.coroot i) = P.coroot '' b.support := by
      ext x; simp
    rw [this, b.span_int_coroot_support, hsc]

@[simp] lemma corootBasisOfSpanEqTop_apply (hsc : span ℤ (range P.coroot) = ⊤) (i : b.support) :
    corootBasisOfSpanEqTop b hsc i = P.coroot i := by
  exact Module.Basis.mk_apply _ _ i

/-- **Saturation of sub-coroot lattices.** If the coroots span `N`, then for `J ⊆ b.support`, any
`y ∈ N` with `n • y ∈ span_ℤ {α_j^∨ : j ∈ J}` for some `n ≠ 0` lies in `span_ℤ {α_j^∨ : j ∈ J}`. -/
theorem mem_span_coroot_of_smul_mem (hsc : span ℤ (range P.coroot) = ⊤) {J : Set ι}
    (hJ : J ⊆ b.support) {y : N} {n : ℤ} (hn : n ≠ 0)
    (hy : n • y ∈ span ℤ (P.coroot '' J)) : y ∈ span ℤ (P.coroot '' J) := by
  set B := corootBasisOfSpanEqTop b hsc
  have himg : P.coroot '' J = B '' {i : b.support | (i : ι) ∈ J} := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hJ hj⟩, hj, by simp [B]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simp [B]⟩
  rw [himg, Module.Basis.mem_span_image] at hy ⊢
  intro i hi
  by_contra hiJ
  have hne : B.repr y i ≠ 0 := by simpa using hi
  have : (B.repr (n • y)) i = n * B.repr y i := by simp
  exact hiJ (hy (by simp [hn, hne]))

/-- The span of the coroots in `J` and the span of the remaining simple coroots are complementary
when the coroots span `N`. -/
theorem isCompl_span_coroot (hsc : span ℤ (range P.coroot) = ⊤) {J : Set ι}
    (hJ : J ⊆ b.support) :
    IsCompl (span ℤ (P.coroot '' J)) (span ℤ (P.coroot '' ((b.support : Set ι) \ J))) := by
  set B := corootBasisOfSpanEqTop b hsc
  have h1 : P.coroot '' J = B '' {i : b.support | (i : ι) ∈ J} := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hJ hj⟩, hj, by simp [B]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simp [B]⟩
  have h2 : P.coroot '' ((b.support : Set ι) \ J) = B '' {i : b.support | (i : ι) ∉ J} := by
    ext x
    constructor
    · rintro ⟨j, ⟨hj, hjJ⟩, rfl⟩
      exact ⟨⟨j, hj⟩, hjJ, by simp [B]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, ⟨i.2, hi⟩, by simp [B]⟩
  rw [h1, h2]
  have hc : IsCompl {i : b.support | (i : ι) ∈ J} {i : b.support | (i : ι) ∉ J} := isCompl_compl
  exact B.linearIndependent.isCompl_span_image B.span_eq
    hc

end RootPairing

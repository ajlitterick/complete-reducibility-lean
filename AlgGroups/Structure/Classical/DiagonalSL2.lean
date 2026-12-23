/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.BlockSubgroups
import AlgGroups.Foundations.Lie.SL2

/-!
# Diagonal images of `SL₂` in classical groups

Let `k` be a field. A *polynomial representation* of `SL₂` (`DiagonalSL2.PolyRep k n`) is a rule
`ρ_T : Mat₂(T) → Matₙ(T)`, for every commutative `k`-algebra `T`, natural in `T`, multiplicative,
with `ρ(1) = 1`. Applied to the generic matrix `X = (x_{ij})` of `SL₂` it gives a bialgebra map
`PolyRep.toBialgHom : GLHopf k n →ₐc[k] SLHopf k (Fin 2)`, the comorphism of `SL₂ → GL_n`,
`g ↦ ρ(g)`, whose kernel is the ideal of the closed image `X`.

* `PolyRep.pointsEquiv_comp`: the `k`-point `x` of `SL₂` (the matrix `X.map x ∈ SL₂(k)`) maps to
  `ρ_k(X.map x)`.
* `PolyRep.matrixGroupIdeal_le_ker`: if `ρ_k(SL₂(k)) ⊆ S`, then the image lies in the closure of
  `S`; `PolyRep.matrixIdentityIdeal_le_ker`: it lies in the identity component (`SL₂` is
  connected).

## Type `C`: the diagonal `SL₂` in `Sp(W ⊥ ⋯ ⊥ W)`

`natDiag l P = [[P₀₀ 1, P₀₁ 1], [P₁₀ 1, P₁₁ 1]]` on `k^{l ⊕ l}`: `SL₂` acts on each hyperbolic pair
`⟨e_{inl i}, e_{inr i}⟩` by its natural module `W`, so this is the diagonal `SL₂` on `W^{|l|}`.

* `natDiag_mem_symplecticGroup`: it preserves `ω_std` when `det P = 1`.
* `diagSp a b`: the bialgebra map for `l = Fin (a + b)`;
  `blockIdeal_le_ker_diagSp`: the image `X` lies in `H = (Sp(V₁) × Sp(V₂))°`, the block subgroup
  of `BlockSubgroups.lean` (`V₁` = first `a` copies of `W`, `V₂` = the last `b`), and
  `spConnIdeal_le_ker_diagSp`: `X ⊆ Sp°`. For `W ⊥ W ⊥ W` and `H` of type
  `C₂A₁` take `a = 2, b = 1`.
-/

open scoped Matrix TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace DiagonalSL2

open ClassicalForms

section PolyRep

variable (k : Type u) [Field k]

/-- A polynomial representation `SL₂ → GL_n` over `k`: a rule `P ↦ ρ_T(P)` on `2 × 2` matrices over
every commutative `k`-algebra `T`, natural in `T`, multiplicative and unital. -/
structure PolyRep (n : Type) [Fintype n] [DecidableEq n] where
  /-- The representation on `T`-points. -/
  ρ : (T : Type u) → [CommRing T] → [Algebra k T] → Matrix (Fin 2) (Fin 2) T → Matrix n n T
  map_ρ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (f : T →ₐ[k] T') (P : Matrix (Fin 2) (Fin 2) T), ρ T' (P.map f) = (ρ T P).map f
  ρ_mul : ∀ {T : Type u} [CommRing T] [Algebra k T] (P Q : Matrix (Fin 2) (Fin 2) T),
    ρ T (P * Q) = ρ T P * ρ T Q
  ρ_one : ∀ {T : Type u} [CommRing T] [Algebra k T], ρ T 1 = 1

variable {k}

/-- The generic matrix `(x_{ij})` of `SL₂`, with entries in `SLHopf k (Fin 2)`. -/
noncomputable def coordMat : Matrix (Fin 2) (Fin 2) (SLHopf k (Fin 2)) :=
  Matrix.of (SL2.coord k)

lemma coordMat_det : (coordMat (k := k)).det = 1 := by
  rw [Matrix.det_fin_two]
  exact SL2.coord_det k

namespace PolyRep

variable {n : Type} [Fintype n] [DecidableEq n] (R : PolyRep k n)

lemma ρ_mul_adjugate {T : Type u} [CommRing T] [Algebra k T] (P : Matrix (Fin 2) (Fin 2) T)
    (hP : P.det = 1) : R.ρ T P * R.ρ T P.adjugate = 1 := by
  rw [← R.ρ_mul, Matrix.mul_adjugate, hP, one_smul, R.ρ_one]

lemma ρ_adjugate_mul {T : Type u} [CommRing T] [Algebra k T] (P : Matrix (Fin 2) (Fin 2) T)
    (hP : P.det = 1) : R.ρ T P.adjugate * R.ρ T P = 1 := by
  rw [← R.ρ_mul, Matrix.adjugate_mul, hP, one_smul, R.ρ_one]

/-- `ρ_T(P)` as an element of `GL_n(T)`, for `det P = 1`. -/
def toGL {T : Type u} [CommRing T] [Algebra k T] (P : Matrix (Fin 2) (Fin 2) T)
    (hP : P.det = 1) : Matrix.GeneralLinearGroup n T :=
  ⟨R.ρ T P, R.ρ T P.adjugate, R.ρ_mul_adjugate P hP, R.ρ_adjugate_mul P hP⟩

/-- The comorphism of `SL₂ → GL_n`, `g ↦ ρ(g)`, as an algebra map: `x_{ij} ↦ ρ(X)_{ij}`. -/
noncomputable def toAlgHom : GLHopf k n →ₐ[k] SLHopf k (Fin 2) :=
  ((GLHopf.pointsEquiv k (SLHopf k (Fin 2)) n).symm (R.toGL coordMat coordMat_det)).ofConv

lemma toAlgHom_glX (i j : n) : R.toAlgHom (glX k n i j) = R.ρ _ coordMat i j := by
  have h := congrArg (fun g : Matrix.GeneralLinearGroup n (SLHopf k (Fin 2)) => g.val i j)
    (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv k (SLHopf k (Fin 2)) n)
      (R.toGL coordMat coordMat_det))
  exact h

lemma comp_toAlgHom_glX {T : Type u} [CommRing T] [Algebra k T] (f : SLHopf k (Fin 2) →ₐ[k] T)
    (i j : n) : f (R.toAlgHom (glX k n i j)) = R.ρ T (coordMat.map f) i j := by
  rw [toAlgHom_glX, R.map_ρ]
  rfl

lemma coordMat_map_counit :
    (coordMat (k := k)).map (Bialgebra.counitAlgHom k (SLHopf k (Fin 2))) = 1 := by
  ext i j
  simp [coordMat, Matrix.one_apply]

lemma coordMat_map_comul :
    (coordMat (k := k)).map (Bialgebra.comulAlgHom k (SLHopf k (Fin 2))) =
      (coordMat.map (Algebra.TensorProduct.includeLeft :
          SLHopf k (Fin 2) →ₐ[k] SLHopf k (Fin 2) ⊗[k] SLHopf k (Fin 2))) *
        coordMat.map (Algebra.TensorProduct.includeRight :
          SLHopf k (Fin 2) →ₐ[k] SLHopf k (Fin 2) ⊗[k] SLHopf k (Fin 2)) := by
  ext i j
  simp [coordMat, Matrix.mul_apply, SL2.comul_coord]

/-- **The comorphism of `ρ : SL₂ → GL_n`** as a bialgebra map. -/
noncomputable def toBialgHom : GLHopf k n →ₐc[k] SLHopf k (Fin 2) :=
  BialgHom.ofAlgHom R.toAlgHom
    (by
      apply glHopf_algHom_ext k n
      intro i j
      rw [AlgHom.comp_apply, R.comp_toAlgHom_glX, coordMat_map_counit, R.ρ_one]
      change _ = glCounit k n (glX k n i j)
      rw [glCounit_glX, Matrix.one_apply])
    (by
      apply glHopf_algHom_ext k n
      intro i j
      rw [AlgHom.comp_apply, AlgHom.comp_apply, R.comp_toAlgHom_glX, coordMat_map_comul,
        R.ρ_mul, R.map_ρ, R.map_ρ]
      change Algebra.TensorProduct.map R.toAlgHom R.toAlgHom (glComul k n (glX k n i j)) = _
      rw [glComul_glX, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.TensorProduct.map_tmul, R.toAlgHom_glX, R.toAlgHom_glX]
      simp [Algebra.TensorProduct.tmul_mul_tmul])

@[simp]
lemma toBialgHom_apply (f : GLHopf k n) : R.toBialgHom f = R.toAlgHom f := rfl

/-- The `k`-point `x` of `SL₂`, i.e. the matrix `X.map x ∈ SL₂(k)`, maps to `ρ_k(X.map x)`. -/
theorem pointsEquiv_comp (x : SLHopf k (Fin 2) →ₐ[k] k) :
    (GLHopf.pointsEquiv k k n (WithConv.toConv (x.comp R.toAlgHom)) : Matrix n n k) =
      R.ρ k (coordMat.map x) := by
  ext i j
  exact R.comp_toAlgHom_glX x i j

lemma coordMat_map_det (x : SLHopf k (Fin 2) →ₐ[k] k) : (coordMat.map x).det = 1 := by
  have h := RingHom.map_det x.toRingHom coordMat
  rw [coordMat_det, map_one] at h
  exact h.symm

/-- **The image lies in the closure of `S`** when `ρ_k(SL₂(k)) ⊆ S`. -/
theorem matrixGroupIdeal_le_ker [IsAlgClosed k] (S : Subgroup (Matrix.GeneralLinearGroup n k))
    (hS : ∀ g : Matrix.GeneralLinearGroup n k,
      (∃ A : Matrix (Fin 2) (Fin 2) k, A.det = 1 ∧ (g : Matrix n n k) = R.ρ k A) → g ∈ S) :
    matrixGroupIdeal k n S ≤ RingHom.ker R.toBialgHom.toAlgHom.toRingHom := by
  intro f hf
  change R.toAlgHom f = 0
  refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun x => ?_).eq_zero
  set g := GLHopf.pointsEquiv k k n (WithConv.toConv (x.comp R.toAlgHom)) with hg
  have hgS : g ∈ S := hS g ⟨coordMat.map x, coordMat_map_det x, R.pointsEquiv_comp x⟩
  have h := (mem_vanishingIdeal_iff k _ _ f).mp hf _ ⟨g, hgS, rfl⟩
  simpa [hg] using h

/-- **The image is connected**: it lies in the identity component of the closure of `S`. -/
theorem matrixIdentityIdeal_le_ker [IsAlgClosed k] (S : Subgroup (Matrix.GeneralLinearGroup n k))
    (hS : ∀ g : Matrix.GeneralLinearGroup n k,
      (∃ A : Matrix (Fin 2) (Fin 2) k, A.det = 1 ∧ (g : Matrix n n k) = R.ρ k A) → g ∈ S) :
    matrixIdentityIdeal k n S ≤ RingHom.ker R.toBialgHom.toAlgHom.toRingHom :=
  matrixIdentityIdeal_le_ker_of_bialgHom S R.toBialgHom (R.matrixGroupIdeal_le_ker S hS)

end PolyRep

end PolyRep

/-! ### Type `C`: the diagonal `SL₂` on `W ⊥ ⋯ ⊥ W`, `W` natural -/

section Natural

variable (l : Type) [Fintype l] [DecidableEq l]

/-- `P` acting on each hyperbolic pair `⟨e_{inl i}, e_{inr i}⟩` of `k^{l ⊕ l}`. -/
def natDiag {T : Type*} [CommRing T] (P : Matrix (Fin 2) (Fin 2) T) :
    Matrix (l ⊕ l) (l ⊕ l) T :=
  Matrix.fromBlocks (P 0 0 • 1) (P 0 1 • 1) (P 1 0 • 1) (P 1 1 • 1)

variable {l}

omit [Fintype l] in
lemma natDiag_apply {T : Type*} [CommRing T] (P : Matrix (Fin 2) (Fin 2) T) (c d : l ⊕ l) :
    natDiag l P c d =
      if Sum.elim id id c = Sum.elim id id d then
        P (Sum.elim (fun _ => 0) (fun _ => 1) c) (Sum.elim (fun _ => 0) (fun _ => 1) d)
      else 0 := by
  rcases c with i | i <;> rcases d with j | j <;>
    simp [natDiag, Matrix.one_apply] <;> congr

omit [Fintype l] in
lemma natDiag_map {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T')
    (P : Matrix (Fin 2) (Fin 2) T) : natDiag l (P.map f) = (natDiag l P).map f := by
  ext c d
  simp only [natDiag_apply, Matrix.map_apply]
  split_ifs <;> simp

lemma natDiag_mul {T : Type*} [CommRing T] (P Q : Matrix (Fin 2) (Fin 2) T) :
    natDiag l (P * Q) = natDiag l P * natDiag l Q := by
  simp only [natDiag, Matrix.fromBlocks_multiply, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, ← add_smul, Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> congr 1 <;> ring

omit [Fintype l] in
lemma natDiag_one {T : Type*} [CommRing T] : natDiag l (1 : Matrix (Fin 2) (Fin 2) T) = 1 := by
  simp [natDiag, Matrix.fromBlocks_one]

/-- `natDiag P` preserves `ω_std` when `det P = 1`. -/
theorem natDiag_mem_symplecticGroup {T : Type*} [CommRing T] (P : Matrix (Fin 2) (Fin 2) T)
    (hP : P.det = 1) : natDiag l P ∈ Matrix.symplecticGroup l T := by
  rw [SymplecticGroup.mem_iff, Matrix.J, natDiag, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  rw [Matrix.det_fin_two] at hP
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, zero_add, add_zero, smul_smul, ← add_smul, ← neg_smul]
  congr 1
  · rw [show P 0 0 * P 0 1 + P 0 1 * -P 0 0 = 0 by ring, zero_smul]
  · rw [show P 1 0 * P 0 1 + P 1 1 * -P 0 0 = -1 by linear_combination -hP, neg_smul, one_smul]
  · rw [show P 0 0 * P 1 1 + P 0 1 * -P 1 0 = 1 by linear_combination hP, one_smul]
  · rw [show P 1 0 * P 1 1 + P 1 1 * -P 1 0 = 0 by ring, zero_smul]

variable (k : Type u) [Field k]

/-- The diagonal `SL₂ → Sp(W^{|l|})`, `W` the natural module, as a polynomial representation. -/
def natRep (l : Type) [Fintype l] [DecidableEq l] : PolyRep k (l ⊕ l) where
  ρ _ _ _ P := natDiag l P
  map_ρ f P := natDiag_map f.toRingHom P
  ρ_mul P Q := natDiag_mul P Q
  ρ_one := natDiag_one

/-- **The diagonal `SL₂` in `Sp_{2(a+b)}`** (on `W^{a+b}`), as the comorphism
`GLHopf k (N ⊕ N) → SLHopf k (Fin 2)`. -/
noncomputable def diagSp (a b : ℕ) : GLHopf k (Fin (a + b) ⊕ Fin (a + b)) →ₐc[k] SLHopf k (Fin 2) :=
  (natRep k (Fin (a + b))).toBialgHom

variable {k}

/-- `X` lies in the block subgroup `H = (Sp(V₁) × Sp(V₂))°`. -/
theorem blockIdeal_le_ker_diagSp [IsAlgClosed k] (a b : ℕ) :
    blockIdeal a b k ≤ RingHom.ker (diagSp k a b).toAlgHom.toRingHom := by
  refine (natRep k (Fin (a + b))).matrixIdentityIdeal_le_ker (blockSp a b k) ?_
  rintro g ⟨A, hA, hg⟩
  rw [mem_blockSp_iff, ClassicalForms.mem_spGroup_ωStd_iff, hg]
  refine ⟨natDiag_mem_symplecticGroup A hA, fun c d hcd => ?_⟩
  change natDiag (Fin (a + b)) A c d = 0
  rw [natDiag_apply]
  split_ifs with h
  · exact absurd (by unfold SameBlk InFirstBlock; rw [show spIdx a b c = spIdx a b d from h]) hcd
  · rfl

/-- `X ⊆ Sp°`. -/
theorem spConnIdeal_le_ker_diagSp [IsAlgClosed k] (a b : ℕ) :
    spConnIdeal (Fin (a + b)) k ≤ RingHom.ker (diagSp k a b).toAlgHom.toRingHom :=
  (spConnIdeal_le_blockIdeal a b).trans (blockIdeal_le_ker_diagSp a b)

end Natural

end DiagonalSL2
end GroupScheme
end AlgebraicGeometry

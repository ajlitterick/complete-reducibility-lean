/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.WeightTorus
import AlgGroups.Foundations.MatrixGroup.Curves
import AlgGroups.Foundations.ClassicalForms
import AlgGroups.RootData.ClassicalRoots

/-!
# The symplectic group `Sp_{2n}`: identity component, torus and root curves

Fix `l` a finite type and `k` an algebraically closed field. `Sp = Sp(k^{l ⊕ l}, ω_std)` is the
reduced closed subgroup of `GL_{2n}` with Hopf ideal `spIdeal ω_std`.

* `spConnIdeal l k`: the Hopf ideal of `Sp°`, as an ideal of `GLHopf k (l ⊕ l)`
  (`matrixIdentityIdeal` of `spGroup`); `GLHopf ⧸ spConnIdeal` is a domain.
* `matrixIdentityIdeal_le_ker_of_bialgHom`: **generic**: if a bialgebra map `GLHopf k n → C` to a
  domain kills `matrixGroupIdeal S`, it kills `matrixIdentityIdeal S` (a connected group
  `Spec C ⊆ G` lies in `G°`).
* `spWeights n : Fin n ⊕ Fin n → ℤ^n`, `inl i ↦ ε_i`, `inr i ↦ -ε_i`; `spTorusIdeal` is the
  diagonal torus `wtTorusIdeal k (spWeights n)`; `spConnIdeal_le_spTorusIdeal`: `T ⊆ Sp°`;
  `isTorusIdeal_map_spTorusIdeal`: its image in `A_Sp` is a torus ideal.
* `IsSpMat E`: `Eᵀ J + J E = 0`. `rootCurve E` is the curve `1 + X E`; if `E² = 0` and `E ∈ sp`,
  it lies in `Sp` and each of its points lies in `Sp°` (`rootElem_kills_spConnIdeal`).
* `exists_isRootMat`: for each `α ∈ Φ_C` (`ClassicalRoots.PhiC n`) there is `E` with `E² = 0`,
  `E ∈ sp`, `E_ab ≠ 0 → w a - w b = α` and some entry equal to `1`.
-/

open Polynomial
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

/-- **A connected group inside `G` lies in `G°`, ideal form.** If a bialgebra map
`ψ : GLHopf k n → C` to a domain kills `I(S)`, then it kills the ideal of `S°`. -/
theorem matrixIdentityIdeal_le_ker_of_bialgHom (S : Subgroup (Matrix.GeneralLinearGroup n k))
    {C : Type u} [CommRing C] [IsDomain C] [Bialgebra k C] (ψ : GLHopf k n →ₐc[k] C)
    (h : matrixGroupIdeal k n S ≤ RingHom.ker ψ.toAlgHom.toRingHom) :
    matrixIdentityIdeal k n S ≤ RingHom.ker ψ.toAlgHom.toRingHom := by
  set I := matrixGroupIdeal k n S
  let φ : (GLHopf k n ⧸ I) →ₐ[k] C :=
    Ideal.Quotient.liftₐ I ψ.toAlgHom (fun a ha => h ha)
  have hq : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hple⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (GLHopf k n ⧸ I)))
    (J := RingHom.ker φ.toRingHom) bot_le
  have hcounit : RingHom.ker φ.toRingHom ≤
      RingHom.ker (Bialgebra.counitAlgHom k (GLHopf k n ⧸ I)).toRingHom := by
    intro a ha
    obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : ψ f' = 0 := ha
    have h2 : Coalgebra.counit (R := k) (ψ f') = Coalgebra.counit (R := k) f' :=
      LinearMap.congr_fun ψ.counit_comp f'
    have h3 : Coalgebra.counit (R := k) (Ideal.Quotient.mk I f') =
        Coalgebra.counit (R := k) f' :=
      LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) I).counit_comp f'
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk I f') = 0
    rw [h3, ← h2, h1]; simp
  have hpeq := eq_identityComponentIdeal_of_mem_minimalPrimes k _ hp (hple.trans hcounit)
  intro f hf
  have hf' : Ideal.Quotient.mk I f ∈ identityComponentIdeal k (GLHopf k n ⧸ I) := by
    have : Ideal.Quotient.mk (identityComponentIdeal k (GLHopf k n ⧸ I)) (Ideal.Quotient.mk I f)
        = 0 := hf
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  rw [← hpeq] at hf'
  exact hple hf'

end Generic

section Sp

variable (l : Type) [Fintype l] [DecidableEq l] (k : Type u) [Field k] [IsAlgClosed k]

open ClassicalForms

/-- The Hopf ideal of `Sp(k^{l ⊕ l}, ω_std)°` as an ideal of `GLHopf k (l ⊕ l)`. -/
noncomputable def spConnIdeal : Ideal (GLHopf k (l ⊕ l)) :=
  matrixIdentityIdeal k (l ⊕ l) (spGroup k (l ⊕ l) (ωStd l k))

instance isHopfIdeal_spConnIdeal : (spConnIdeal l k).IsHopfIdeal k :=
  isHopfIdeal_matrixIdentityIdeal k _ _

lemma spIdeal_le_spConnIdeal : spIdeal k (l ⊕ l) (ωStd l k) ≤ spConnIdeal l k :=
  matrixGroupIdeal_le_matrixIdentityIdeal k _ _

instance isPrime_spConnIdeal : (spConnIdeal l k).IsPrime := by
  unfold spConnIdeal matrixIdentityIdeal
  exact RingHom.ker_isPrime _

/-- `A_Sp = k[Sp°]` is a domain. -/
instance isDomain_quotient_spConnIdeal : IsDomain (GLHopf k (l ⊕ l) ⧸ spConnIdeal l k) :=
  Ideal.Quotient.isDomain _

end Sp

section Torus

variable (k : Type u) [Field k] [IsAlgClosed k]

open ClassicalForms

/-- The torus weights of `Sp_{2n}` on `k^{2n}`: `inl i ↦ ε_i`, `inr i ↦ -ε_i` in `ℤ^n`. -/
def spWeights (n : ℕ) : Fin n ⊕ Fin n → (Fin n → ℤ) :=
  Sum.elim ClassicalRoots.eps fun i => -ClassicalRoots.eps i

@[simp] lemma spWeights_inl (n : ℕ) (i : Fin n) : spWeights n (Sum.inl i) = ClassicalRoots.eps i :=
  rfl

@[simp] lemma spWeights_inr (n : ℕ) (i : Fin n) :
    spWeights n (Sum.inr i) = -ClassicalRoots.eps i := rfl

lemma closure_spWeights (n : ℕ) : AddSubgroup.closure (Set.range (spWeights n)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i, v i • ClassicalRoots.eps i := by
    ext j
    simp [ClassicalRoots.eps, Pi.single_apply]
  rw [hv]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
  exact AddSubgroup.subset_closure ⟨Sum.inl i, rfl⟩

/-- The diagonal torus `{diag(t, t⁻¹)}` of `Sp_{2n}`, as an ideal of `GLHopf k (Fin n ⊕ Fin n)`. -/
noncomputable def spTorusIdeal (n : ℕ) : Ideal (GLHopf k (Fin n ⊕ Fin n)) :=
  wtTorusIdeal.{u} k (spWeights n)

/-- A diagonal matrix `g` with `g_{ii} g_{i'i'} = 1` is symplectic. -/
lemma mem_spGroup_of_diagonal {l : Type} [Fintype l] [DecidableEq l] {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (l ⊕ l) K)
    (hoff : ∀ a b, a ≠ b → (g : Matrix (l ⊕ l) (l ⊕ l) K) a b = 0)
    (hinv : ∀ i, (g : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inl i) *
      (g : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inr i) (Sum.inr i) = 1) :
    g ∈ spGroup K (l ⊕ l) (ωStd l K) := by
  rw [mem_spGroup_ωStd_iff, SymplecticGroup.mem_iff']
  have hd : (Units.val g : Matrix (l ⊕ l) (l ⊕ l) K) =
      Matrix.diagonal fun a => (Units.val g : Matrix (l ⊕ l) (l ⊕ l) K) a a := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hoff a b h]
  generalize (fun a => (Units.val g : Matrix (l ⊕ l) (l ⊕ l) K) a a) = d at hd
  have hinv' : ∀ i, d (Sum.inl i) * d (Sum.inr i) = 1 := by
    intro i; have := hinv i; rw [hd] at this; simpa using this
  rw [hd, Matrix.diagonal_transpose]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
  all_goals
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      first
        | exact hinv' i
        | (rw [mul_comm]; exact hinv' i)
    · simp [h]

omit [IsAlgClosed k] in
lemma wtBialgHom_glX' {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (w : n → (Fin r → ℤ))
    (i j : n) :
    wtBialgHom.{u} k w (glX k n i j) =
      if i = j then AddMonoidAlgebra.single (wtVec.{u} w i) (1 : k) else 0 := by
  change GLHopf.latticeBialgHom k (wtVec.{u} w) (glX k n i j) = _
  rw [GLHopf.latticeBialgHom_glX]

omit [IsAlgClosed k] in
lemma pointsEquiv_apply_entry {n : Type} [Fintype n] [DecidableEq n]
    (p : WithConv (GLHopf k n →ₐ[k] k)) (i j : n) :
    ((GLHopf.pointsEquiv k k n p : Matrix.GeneralLinearGroup n k) : Matrix n n k) i j =
      p.ofConv (glX k n i j) := rfl

/-- The diagonal torus lies in `Sp`: `I(Sp) ≤ I(T)`. -/
theorem spIdeal_le_spTorusIdeal (n : ℕ) :
    spIdeal k (Fin n ⊕ Fin n) (ωStd (Fin n) k) ≤ spTorusIdeal.{u} k n := by
  intro f hf
  by_contra hne
  have hne' : wtBialgHom.{u} k (spWeights n) f ≠ 0 := fun h =>
    hne ((mem_wtTorusIdeal k (spWeights n) f).2 h)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
  let ψ : GLHopf k (Fin n ⊕ Fin n) →ₐ[k] k := φ.comp (wtBialgHom.{u} k (spWeights n)).toAlgHom
  let g := GLHopf.pointsEquiv k k (Fin n ⊕ Fin n) (WithConv.toConv ψ)
  have hent : ∀ a b, ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) a b =
      φ (if a = b then AddMonoidAlgebra.single (wtVec.{u} (spWeights n) a) (1 : k) else 0) :=
    fun a b => by
      rw [pointsEquiv_apply_entry]
      change φ (wtBialgHom.{u} k (spWeights n) (glX k _ a b)) = _
      rw [wtBialgHom_glX']
  have hg : g ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k) := by
    refine mem_spGroup_of_diagonal g (fun a b hab => ?_) (fun i => ?_)
    · rw [hent, ite_eq_right hab, map_zero]
    · rw [hent, hent, ite_eq_left rfl, ite_eq_left rfl, ← map_mul, AddMonoidAlgebra.single_mul_single]
      have h0 : wtVec.{u} (spWeights n) (Sum.inl i) + wtVec.{u} (spWeights n) (Sum.inr i) = 0 := by
        apply ULift.ext
        simp [wtVec, spWeights]
      rw [h0, mul_one, ← AddMonoidAlgebra.one_def, map_one]
  have hmem : WithConv.toConv ψ ∈ matrixPoints k (Fin n ⊕ Fin n)
      (spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k)) :=
    ⟨g, hg, by simp [g]⟩
  have h1 := (mem_vanishingIdeal_iff k _ _ f).1 hf _ hmem
  exact hφ h1

/-- The diagonal torus lies in `Sp°`: `I(Sp°) ≤ I(T)`. -/
theorem spConnIdeal_le_spTorusIdeal (n : ℕ) :
    spConnIdeal (Fin n) k ≤ spTorusIdeal.{u} k n := by
  have h := matrixIdentityIdeal_le_ker_of_bialgHom
    (spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k)) (wtBialgHom.{u} k (spWeights n))
    (spIdeal_le_spTorusIdeal k n)
  exact h

/-- The image of the diagonal torus in `A_Sp = k[Sp°]` is a torus ideal. -/
theorem isTorusIdeal_map_spTorusIdeal (n : ℕ) :
    IsTorusIdeal k (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k)
      ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k))) :=
  isTorusIdeal_map_wtTorusIdeal k (closure_spWeights n) _ (spConnIdeal_le_spTorusIdeal k n)

end Torus

section RootCurves

variable {l : Type} [Fintype l] [DecidableEq l] {k : Type u} [Field k]

open ClassicalForms

/-- `E ∈ sp = {X : XᵀJ + JX = 0}` for the standard form `J = Matrix.J`. -/
def IsSpMat (E : Matrix (l ⊕ l) (l ⊕ l) k) : Prop :=
  Eᵀ * Matrix.J l k + Matrix.J l k * E = 0

/-- If `E ∈ sp` and `E² = 0` then `1 + tE` is symplectic. -/
lemma one_add_smul_mem_symplecticGroup {E : Matrix (l ⊕ l) (l ⊕ l) k} (hE : IsSpMat E)
    (h2 : E * E = 0) (t : k) : (1 + t • E) ∈ Matrix.symplecticGroup l k := by
  rw [SymplecticGroup.mem_iff']
  have h1 : Eᵀ * Matrix.J l k = -(Matrix.J l k * E) := eq_neg_of_add_eq_zero_left hE
  have key : Eᵀ * Matrix.J l k * E = 0 := by
    rw [h1, neg_mul, Matrix.mul_assoc, h2]; simp
  calc (1 + t • E)ᵀ * Matrix.J l k * (1 + t • E)
      = Matrix.J l k + t • (Eᵀ * Matrix.J l k + Matrix.J l k * E) +
          (t * t) • (Eᵀ * Matrix.J l k * E) := by
        simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, add_mul,
          mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
        abel
    _ = Matrix.J l k := by rw [hE, key]; simp

/-- The root element `1 + tE` of a nilpotent `E` with `E² = 0`, as an element of `GL`. -/
def rootElem (E : Matrix (l ⊕ l) (l ⊕ l) k) (h2 : E * E = 0) (t : k) :
    Matrix.GeneralLinearGroup (l ⊕ l) k :=
  ⟨1 + t • E, 1 - t • E,
    by simp [add_mul, mul_sub, h2],
    by simp [sub_mul, mul_add, h2]⟩

@[simp] lemma coe_rootElem (E : Matrix (l ⊕ l) (l ⊕ l) k) (h2 : E * E = 0) (t : k) :
    ((rootElem E h2 t : Matrix.GeneralLinearGroup (l ⊕ l) k) : Matrix (l ⊕ l) (l ⊕ l) k) =
      1 + t • E := rfl

lemma rootElem_mem_spGroup {E : Matrix (l ⊕ l) (l ⊕ l) k} (hE : IsSpMat E) (h2 : E * E = 0)
    (t : k) : rootElem E h2 t ∈ spGroup k (l ⊕ l) (ωStd l k) :=
  (mem_spGroup_ωStd_iff l k _).2 (one_add_smul_mem_symplecticGroup hE h2 t)

/-- The root curve `t ↦ 1 + tE`. -/
noncomputable def rootCurve (E : Matrix (l ⊕ l) (l ⊕ l) k) : Matrix (l ⊕ l) (l ⊕ l) k[X] :=
  1 + (Polynomial.X : k[X]) • E.map Polynomial.C

lemma isCurveIn_rootCurve {E : Matrix (l ⊕ l) (l ⊕ l) k} (hE : IsSpMat E) (h2 : E * E = 0) :
    IsCurveIn (spGroup k (l ⊕ l) (ωStd l k)) (rootCurve E) where
  at_zero := by
    ext a b
    by_cases hab : a = b <;> simp [rootCurve, Matrix.one_apply, hab]
  mem t := ⟨rootElem E h2 t, rootElem_mem_spGroup hE h2 t, by
    ext a b
    by_cases hab : a = b <;> simp [rootCurve, hab] <;> ring⟩

/-- The `Sp`-matrix with blocks `A, B, C, -Aᵀ`. -/
def spMat (A B C : Matrix l l k) : Matrix (l ⊕ l) (l ⊕ l) k :=
  Matrix.fromBlocks A B C (-Aᵀ)

lemma isSpMat_spMat (A B C : Matrix l l k) (hB : Bᵀ = B) (hC : Cᵀ = C) :
    IsSpMat (spMat A B C) := by
  simp [IsSpMat, spMat, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hB, hC]
  rw [Matrix.fromBlocks_add]
  simp

variable [IsAlgClosed k]

/-- **Root curves lie in `Sp°`.** Every point `x_E(t) = 1 + tE` of the root curve of `E ∈ sp`
with `E² = 0` kills the ideal of `Sp°`. -/
theorem rootElem_kills_spConnIdeal {E : Matrix (l ⊕ l) (l ⊕ l) k} (hE : IsSpMat E)
    (h2 : E * E = 0) (t : k) {f : GLHopf k (l ⊕ l)} (hf : f ∈ spConnIdeal l k) :
    ((GLHopf.pointsEquiv k k (l ⊕ l)).symm (rootElem E h2 t)).ofConv f = 0 := by
  have hc := isCurveIn_rootCurve hE h2
  have h0 := curveMap_eq_zero_of_mem_matrixIdentityIdeal hc hf
  have := eval_curveMap (hu := hc.isUnit_det) t (rootElem E h2 t) (by
    ext a b
    by_cases hab : a = b <;> simp [rootCurve, hab] <;> ring) f
  rw [h0] at this
  simpa using this.symm

end RootCurves

section RootMats

variable {k : Type u} [Field k]

open ClassicalForms ClassicalRoots

/-- The weight bookkeeping of the three block types of `spMat`. -/
lemma spMat_weight_A {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (α : Fin n → ℤ)
    (hA : ∀ p q, A p q ≠ 0 → eps p - eps q = α) :
    ∀ a b, spMat A 0 0 a b ≠ 0 → spWeights n a - spWeights n b = α := by
  intro a b hab
  rcases a with p | p <;> rcases b with q | q
  · exact hA p q (by simpa [spMat] using hab)
  · simp [spMat] at hab
  · simp [spMat] at hab
  · have : A q p ≠ 0 := by simpa [spMat] using hab
    have := hA q p this
    simp only [spWeights_inr]
    rw [← this]; abel

lemma spMat_weight_B {n : ℕ} (B : Matrix (Fin n) (Fin n) k) (α : Fin n → ℤ)
    (hB : ∀ p q, B p q ≠ 0 → eps p + eps q = α) :
    ∀ a b, spMat 0 B 0 a b ≠ 0 → spWeights n a - spWeights n b = α := by
  intro a b hab
  rcases a with p | p <;> rcases b with q | q
  · simp [spMat] at hab
  · have := hB p q (by simpa [spMat] using hab)
    simp only [spWeights_inl, spWeights_inr]
    rw [← this]; abel
  · simp [spMat] at hab
  · simp [spMat] at hab

lemma spMat_weight_C {n : ℕ} (C : Matrix (Fin n) (Fin n) k) (α : Fin n → ℤ)
    (hC : ∀ p q, C p q ≠ 0 → -(eps p + eps q) = α) :
    ∀ a b, spMat 0 0 C a b ≠ 0 → spWeights n a - spWeights n b = α := by
  intro a b hab
  rcases a with p | p <;> rcases b with q | q
  · simp [spMat] at hab
  · simp [spMat] at hab
  · have := hC p q (by simpa [spMat] using hab)
    simp only [spWeights_inl, spWeights_inr]
    rw [← this]; abel
  · simp [spMat] at hab

/-- `E` is a nilpotent (`E² = 0`) element of `sp_{2n}` of weight `α` with some entry `1`. -/
def IsRootMat {n : ℕ} (α : Fin n → ℤ) (E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) : Prop :=
  IsSpMat E ∧ E * E = 0 ∧ (∀ a b, E a b ≠ 0 → spWeights n a - spWeights n b = α) ∧
    ∃ a b, E a b = 1 ∧ spWeights n a - spWeights n b = α

lemma single_ne_zero {n : ℕ} {i j p q : Fin n} (h : (Matrix.single i j (1 : k)) p q ≠ 0) :
    i = p ∧ j = q := by
  by_contra hne
  exact h (by rw [Matrix.single_apply, ite_eq_right hne])

/-- Long root `ε_i - ε_j`. -/
lemma isRootMat_sub {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsRootMat (eps i - eps j) (spMat (Matrix.single i j (1 : k)) 0 0) := by
  refine ⟨isSpMat_spMat _ _ _ (by simp) (by simp), ?_, ?_, ⟨Sum.inl i, Sum.inl j, ?_, ?_⟩⟩
  · have h : Matrix.single i j (1 : k) * Matrix.single i j 1 = 0 :=
      by simp [hij.symm]
    have h' : (Matrix.single i j (1 : k))ᵀ * (Matrix.single i j 1)ᵀ = 0 := by
      rw [← Matrix.transpose_mul, h, Matrix.transpose_zero]
    have h'' : Matrix.single j i (1 : k) * Matrix.single j i 1 = 0 := by simp [hij]
    simp [spMat, Matrix.fromBlocks_multiply, h, h'']
  · refine spMat_weight_A _ _ fun p q hpq => ?_
    obtain ⟨rfl, rfl⟩ := single_ne_zero hpq
    rfl
  · simp [spMat]
  · simp

/-- Long root `ε_i + ε_j`, `i ≠ j`. -/
lemma isRootMat_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsRootMat (eps i + eps j)
      (spMat 0 (Matrix.single i j (1 : k) + Matrix.single j i 1) 0) := by
  refine ⟨isSpMat_spMat _ _ _ ?_ (by simp), ?_, ?_, ⟨Sum.inl i, Sum.inr j, ?_, ?_⟩⟩
  · simp [Matrix.transpose_add, add_comm]
  · simp [spMat, Matrix.fromBlocks_multiply]
  · refine spMat_weight_B _ _ fun p q hpq => ?_
    by_cases h1 : (Matrix.single i j (1 : k)) p q = 0
    · have h2 : (Matrix.single j i (1 : k)) p q ≠ 0 := by
        intro h2; apply hpq; simp [h1, h2]
      obtain ⟨rfl, rfl⟩ := single_ne_zero h2
      rw [add_comm]
    · obtain ⟨rfl, rfl⟩ := single_ne_zero h1
      rfl
  · simp [spMat, hij]
  · simp

/-- Long root `-ε_i - ε_j`, `i ≠ j`. -/
lemma isRootMat_neg_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsRootMat (-(eps i + eps j))
      (spMat 0 0 (Matrix.single i j (1 : k) + Matrix.single j i 1)) := by
  refine ⟨isSpMat_spMat _ _ _ (by simp) ?_, ?_, ?_, ⟨Sum.inr i, Sum.inl j, ?_, ?_⟩⟩
  · simp [Matrix.transpose_add, add_comm]
  · simp [spMat, Matrix.fromBlocks_multiply]
  · refine spMat_weight_C _ _ fun p q hpq => ?_
    by_cases h1 : (Matrix.single i j (1 : k)) p q = 0
    · have h2 : (Matrix.single j i (1 : k)) p q ≠ 0 := by
        intro h2; apply hpq; simp [h1, h2]
      obtain ⟨rfl, rfl⟩ := single_ne_zero h2
      rw [add_comm]
    · obtain ⟨rfl, rfl⟩ := single_ne_zero h1
      rfl
  · simp [spMat, hij]
  · simp; abel

/-- Double root `2 ε_i`. -/
lemma isRootMat_double {n : ℕ} (i : Fin n) :
    IsRootMat ((2 : ℤ) • eps i) (spMat 0 (Matrix.single i i (1 : k)) 0) := by
  refine ⟨isSpMat_spMat _ _ _ (by simp) (by simp), ?_, ?_, ⟨Sum.inl i, Sum.inr i, ?_, ?_⟩⟩
  · simp [spMat, Matrix.fromBlocks_multiply]
  · refine spMat_weight_B _ _ fun p q hpq => ?_
    obtain ⟨rfl, rfl⟩ := single_ne_zero hpq
    rw [two_smul]
  · simp [spMat]
  · simp [two_smul]

/-- Double root `-2 ε_i`. -/
lemma isRootMat_neg_double {n : ℕ} (i : Fin n) :
    IsRootMat ((-2 : ℤ) • eps i) (spMat 0 0 (Matrix.single i i (1 : k))) := by
  refine ⟨isSpMat_spMat _ _ _ (by simp) (by simp), ?_, ?_, ⟨Sum.inr i, Sum.inl i, ?_, ?_⟩⟩
  · simp [spMat, Matrix.fromBlocks_multiply]
  · refine spMat_weight_C _ _ fun p q hpq => ?_
    obtain ⟨rfl, rfl⟩ := single_ne_zero hpq
    simp [neg_smul, two_smul]
  · simp [spMat]
  · simp [neg_smul, two_smul]; abel

/-- **Root elements for `Φ_C`.** Every `α ∈ Φ_C = PhiC n` is the weight of a nilpotent `E ∈ sp_{2n}`
(`E² = 0`) with an entry equal to `1`; so `x_α(t) = 1 + tE` is a root curve in `Sp`. -/
theorem exists_isRootMat {n : ℕ} {α : Fin n → ℤ} (hα : α ∈ PhiC n) :
    ∃ E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k, IsRootMat α E := by
  rw [mem_PhiC] at hα
  rcases hα with ⟨i, j, hij, s, t, hs, ht, rfl⟩ | ⟨i, s, hs, rfl⟩
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact ⟨_, by simpa using isRootMat_add (k := k) hij⟩
    · exact ⟨_, by simpa [sub_eq_add_neg] using isRootMat_sub (k := k) hij⟩
    · exact ⟨_, by simpa [sub_eq_add_neg, add_comm] using isRootMat_sub (k := k) hij.symm⟩
    · exact ⟨_, by
      have := isRootMat_neg_add (k := k) hij
      rw [neg_add] at this
      simpa using this⟩
  · rcases hs with rfl | rfl
    · exact ⟨_, by simpa using isRootMat_double (k := k) i⟩
    · exact ⟨_, by simpa [mul_neg] using isRootMat_neg_double (k := k) i⟩

end RootMats



section RootCurvesPhiC

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

/-- **S4.1 root curves.** For each `α ∈ Φ_C` there is `E` of weight `α` (with an entry `1`) such
that every point `x_α(t) = 1 + tE` of the root curve is a point of `Sp_{2n}°`. -/
theorem exists_rootCurve_in_spConn {α : Fin n → ℤ} (hα : α ∈ ClassicalRoots.PhiC n) :
    ∃ (E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) (h2 : E * E = 0), IsRootMat α E ∧
      ∀ (t : k) {f : GLHopf k (Fin n ⊕ Fin n)}, f ∈ spConnIdeal (Fin n) k →
        ((GLHopf.pointsEquiv k k (Fin n ⊕ Fin n)).symm (rootElem E h2 t)).ofConv f = 0 := by
  obtain ⟨E, hE⟩ := exists_isRootMat (k := k) hα
  exact ⟨E, hE.2.1, hE, fun t _ hf => rootElem_kills_spConnIdeal hE.1 hE.2.1 t hf⟩

end RootCurvesPhiC

end GroupScheme
end AlgebraicGeometry

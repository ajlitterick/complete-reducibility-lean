/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.Symplectic
import AlgGroups.Structure.MatrixGroup.MaxTorus
import AlgGroups.Structure.MatrixGroup.Reductive

/-!
# `Sp°` is reductive with maximal torus the diagonal torus

For `Sp_{2n}° = Spec (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k)`:

* `isMaxTorusIdeal_map_spTorusIdeal`: the image of the diagonal torus `spTorusIdeal` is a maximal
  torus ideal (the centraliser of `T` in `Sp` is `T`: a point commuting with `T` is diagonal, and a
  diagonal symplectic matrix lies in `T`);
* `isReductive_spConn`: `Sp_{2n}°` is reductive (the natural module `k^{2n}` is irreducible under
  `T` and the root elements `1 + E`, hence semisimple), in every characteristic.
-/

open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open ClassicalForms

section Diag

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

/-- The diagonal entries `(u_i, u_i⁻¹)` of a torus element of `Sp_{2n}`. -/
def spDiag (u : Fin n → kˣ) : Fin n ⊕ Fin n → k :=
  Sum.elim (fun i => (u i : k)) fun i => (((u i)⁻¹ : kˣ) : k)

/-- The torus element `diag(u, u⁻¹)` of `GL_{2n}(k)`. -/
def spTorusDiag (u : Fin n → kˣ) : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k :=
  ⟨Matrix.diagonal (spDiag u), Matrix.diagonal (spDiag (fun i => (u i)⁻¹)), by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; rcases a with i | i <;> simp [spDiag], by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; rcases a with i | i <;> simp [spDiag]⟩

omit [IsAlgClosed k] in
@[simp] lemma coe_spTorusDiag (u : Fin n → kˣ) :
    ((spTorusDiag u : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k) : Matrix _ _ k) =
      Matrix.diagonal (spDiag u) := rfl

/-- Two distinct indices are separated by some torus element. -/
lemma exists_spTorusDiag_ne {a b : Fin n ⊕ Fin n} (hab : a ≠ b) :
    ∃ u : Fin n → kˣ, spDiag u a ≠ spDiag u b := by
  classical
  have hinf : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨hs0, hs1, hsm⟩ := hs
  let s' : kˣ := Units.mk0 s hs0
  have hss : (s : k) * s ≠ 1 := by
    intro h
    have : (s - 1) * (s + 1) = 0 := by ring_nf; rw [sq]; linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact hs1 (sub_eq_zero.1 h)
    · exact hsm (eq_neg_of_add_eq_zero_left h)
  have hsi : (s : k)⁻¹ ≠ s := by
    intro h
    apply hss
    calc (s : k) * s = s * s⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ hs0
  have hsi1 : (s : k)⁻¹ ≠ 1 := by
    intro h; apply hs1; simpa using h
  have hui : ∀ i : Fin n, (Function.update (1 : Fin n → kˣ) i s') i = s' :=
    fun i => Function.update_self _ _ _
  have huj : ∀ i j : Fin n, i ≠ j → (Function.update (1 : Fin n → kˣ) i s') j = 1 :=
    fun i j h => Function.update_of_ne (Ne.symm h) _ _
  have hs'1 : ((s' : kˣ) : k) = s := rfl
  have hs'i : (((s')⁻¹ : kˣ) : k) = s⁻¹ := by simp [s']
  rcases a with i | i <;> rcases b with j | j
  · have hij : i ≠ j := fun h => hab (by rw [h])
    refine ⟨Function.update 1 i s', ?_⟩
    simp only [spDiag, Sum.elim_inl, hui, huj i j hij]
    exact fun h => hs1 h
  · by_cases hij : i = j
    · subst hij
      refine ⟨Function.update 1 i s', ?_⟩
      simp only [spDiag, Sum.elim_inl, Sum.elim_inr, hui]
      rw [hs'1, hs'i]
      exact fun h => hsi h.symm
    · refine ⟨Function.update 1 i s', ?_⟩
      simp only [spDiag, Sum.elim_inl, Sum.elim_inr, hui, huj i j hij]
      exact fun h => hs1 h
  · by_cases hij : i = j
    · subst hij
      refine ⟨Function.update 1 i s', ?_⟩
      simp only [spDiag, Sum.elim_inl, Sum.elim_inr, hui]
      rw [hs'1, hs'i]
      exact hsi
    · refine ⟨Function.update 1 j s', ?_⟩
      simp only [spDiag, Sum.elim_inl, Sum.elim_inr, hui, huj j i (Ne.symm hij)]
      exact fun h => hs1 h.symm
  · have hij : i ≠ j := fun h => hab (by rw [h])
    refine ⟨Function.update 1 j s', ?_⟩
    simp only [spDiag, Sum.elim_inr, hui, huj j i (Ne.symm hij)]
    rw [hs'i]
    simpa using hsi1.symm

/-- A diagonal `g ∈ GL_{2n}(k)` with `g_{ii} g_{i'i'} = 1` is a point of the diagonal torus. -/
lemma kills_wtTorusIdeal_of_diagonal {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hoff : ∀ a b, a ≠ b → (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) a b = 0)
    (hinv : ∀ i, (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) (Sum.inl i) (Sum.inl i) *
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) (Sum.inr i) (Sum.inr i) = 1) :
    KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (wtTorusIdeal.{u} k (spWeights n))
      (GLHopf.glPoint g) := by
  classical
  let u : Fin n → kˣ := fun i =>
    Units.mk0 ((g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) (Sum.inl i) (Sum.inl i))
      (left_ne_zero_of_mul_eq_one (hinv i))
  let χ : Multiplicative (DiagM.{u} n) →* kˣ :=
    { toFun := fun v => ∏ i, (u i) ^ (v.toAdd.down i)
      map_one' := by simp
      map_mul' := fun v w => by
        simp only [toAdd_mul, ULift.add_down, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  let φ : AddMonoidAlgebra k (DiagM.{u} n) →ₐ[k] k :=
    (AddMonoidAlgebra.lift k k (DiagM.{u} n)) ((Units.coeHom k).comp χ)
  have hφ : ∀ v : DiagM.{u} n, φ (AddMonoidAlgebra.single v (1 : k)) =
      ((∏ i, (u i) ^ (v.down i) : kˣ) : k) := by
    intro v
    simp [φ, AddMonoidAlgebra.lift_single, χ]
  let ψ : GLHopf k (Fin n ⊕ Fin n) →ₐ[k] k := φ.comp (wtBialgHom.{u} k (spWeights n)).toAlgHom
  have hψ : GLHopf.glPoint g = WithConv.toConv ψ := by
    apply (GLHopf.pointsEquiv k k (Fin n ⊕ Fin n)).injective
    rw [GLHopf.pointsEquiv_glPoint]
    ext a b
    rw [pointsEquiv_apply_entry]
    change _ = φ (wtBialgHom.{u} k (spWeights n) (glX k _ a b))
    rw [wtBialgHom_glX']
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, hφ]
      rcases a with j | j
      · have : ∀ i, (wtVec.{u} (spWeights n) (Sum.inl j)).down i = (Pi.single j 1 : Fin n → ℤ) i := by
          intro i; simp [wtVec, spWeights, ClassicalRoots.eps]
        simp only [this]
        simp [Pi.single_apply, u]
      · have : ∀ i, (wtVec.{u} (spWeights n) (Sum.inr j)).down i = -(Pi.single j 1 : Fin n → ℤ) i := by
          intro i; simp [wtVec, spWeights, ClassicalRoots.eps]
        simp only [this]
        have h1 := hinv j
        have hne : (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) (Sum.inl j) (Sum.inl j) ≠ 0 :=
          left_ne_zero_of_mul_eq_one h1
        simp [Pi.single_apply, u]
        field_simp
        linear_combination h1
    · rw [ite_eq_right hab, map_zero]; exact hoff a b hab
  intro f hf
  rw [hψ]
  change φ (wtBialgHom.{u} k (spWeights n) f) = 0
  rw [(mem_wtTorusIdeal k (spWeights n) f).1 hf, map_zero]

end Diag

section MaxTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

/-- The polynomial `(XᵀJX - J)_{ab}` in `GLHopf k (Fin n ⊕ Fin n)`. -/
noncomputable def spEq (k : Type u) [Field k] (n : ℕ) (a b : Fin n ⊕ Fin n) :
    GLHopf k (Fin n ⊕ Fin n) :=
  ∑ x, ∑ y, glX k _ x a * algebraMap k _ (Matrix.J (Fin n) k x y) * glX k _ y b -
    algebraMap k _ (Matrix.J (Fin n) k a b)

omit [IsAlgClosed k] in
lemma ofConv_spEq (p : WithConv (GLHopf k (Fin n ⊕ Fin n) →ₐ[k] k)) (a b : Fin n ⊕ Fin n) :
    p.ofConv (spEq k n a b) =
      ((((GLHopf.pointsEquiv k k _ p : Matrix.GeneralLinearGroup _ k) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k)ᵀ *
        Matrix.J (Fin n) k *
        ((GLHopf.pointsEquiv k k _ p : Matrix.GeneralLinearGroup _ k) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) -
        Matrix.J (Fin n) k : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k)) a b := by
  simp only [spEq, map_sub, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    pointsEquiv_apply_entry]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

omit [IsAlgClosed k] in
lemma spEq_mem (a b : Fin n ⊕ Fin n) :
    spEq k n a b ∈ spIdeal k (Fin n ⊕ Fin n) (ωStd (Fin n) k) := by
  rw [spIdeal, matrixGroupIdeal, mem_vanishingIdeal_iff]
  rintro p ⟨g, hg, rfl⟩
  rw [ofConv_spEq]
  have hg' := (SymplecticGroup.mem_iff'.1 ((mem_spGroup_ωStd_iff _ _ g).1 hg))
  have : GLHopf.pointsEquiv k k (Fin n ⊕ Fin n)
      ((GLHopf.pointsEquiv k k (Fin n ⊕ Fin n)).symm.toMonoidHom g) = g :=
    (GLHopf.pointsEquiv k k _).apply_symm_apply g
  rw [this, hg', sub_self]; rfl

/-- A point of `GL_{2n}` killing the ideal of `Sp` is a symplectic matrix. -/
lemma mem_spGroup_of_kills (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (h : KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (spConnIdeal (Fin n) k) (GLHopf.glPoint g)) :
    g ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k) := by
  rw [mem_spGroup_ωStd_iff, SymplecticGroup.mem_iff']
  ext a b
  have h1 := h _ (spIdeal_le_spConnIdeal (Fin n) k (spEq_mem a b))
  rw [ofConv_spEq, GLHopf.pointsEquiv_glPoint] at h1
  exact sub_eq_zero.1 h1

omit [IsAlgClosed k] in
/-- A symplectic diagonal matrix has `g_{ii} g_{i'i'} = 1`. -/
lemma diag_inv_of_mem_spGroup (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hg : g ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k))
    (hoff : ∀ a b, a ≠ b → (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) a b = 0) (i : Fin n) :
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) (Sum.inl i) (Sum.inl i) *
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) (Sum.inr i) (Sum.inr i) = 1 := by
  have hg' := SymplecticGroup.mem_iff'.1 ((mem_spGroup_ωStd_iff _ _ g).1 hg)
  have hd : (Units.val g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) =
      Matrix.diagonal fun a => (Units.val g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) a a := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hoff a b h]
  have h1 := congrFun (congrFun hg' (Sum.inl i)) (Sum.inr i)
  generalize (fun a => (Units.val g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) a a) = d at hd
  rw [hd] at h1 ⊢
  simp [Matrix.J, Matrix.fromBlocks, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1 ⊢
  linear_combination h1

/-- Points of `Sp°` commuting with the torus are diagonal. -/
lemma sp_commute_diagonal (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hcomm : ∀ t : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k,
      KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (wtTorusIdeal.{u} k (spWeights n))
        (GLHopf.glPoint t) → t * g = g * t) :
    ∀ a b, a ≠ b → (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) a b = 0 := by
  intro a b hab
  obtain ⟨u, hu⟩ := exists_spTorusDiag_ne (k := k) hab
  have hT : KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (wtTorusIdeal.{u} k (spWeights n))
      (GLHopf.glPoint (spTorusDiag u)) := by
    refine kills_wtTorusIdeal_of_diagonal _ (fun a b hab => ?_) (fun i => ?_)
    · simp [Matrix.diagonal_apply_ne _ hab]
    · simp [spDiag]
  have h1 := congrFun (congrFun (congrArg (fun M : Matrix.GeneralLinearGroup _ k =>
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k)) (hcomm _ hT)) a) b
  simp only [Units.val_mul, coe_spTorusDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  have : (spDiag u a - spDiag u b) * (g : Matrix _ _ k) a b = 0 := by linear_combination h1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hu
  · exact h

variable (k n) in
/-- **The diagonal torus is a maximal torus of `Sp_{2n}°`.** -/
theorem isMaxTorusIdeal_map_spTorusIdeal :
    IsMaxTorusIdeal k (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k)
      ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k))) := by
  refine isMaxTorusIdeal_map_wtTorusIdeal (closure_spWeights n) (spConnIdeal (Fin n) k)
    (spConnIdeal_le_spTorusIdeal k n) (fun g _ hcomm => sp_commute_diagonal g hcomm)
    ⟨1, one_pos, fun g hg hdiag => ⟨g, ?_, by simp⟩⟩
  exact kills_wtTorusIdeal_of_diagonal g hdiag
    (diag_inv_of_mem_spGroup g (mem_spGroup_of_kills g hg) hdiag)

end MaxTorus

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

omit [IsAlgClosed k] in
/-- For `c ≠ d` there is `E ∈ sp_{2n}` with `E² = 0` and `E e_d = e_c`, whose nonzero entries are in the
positions `(c, d)` and `(d', c')`, where `'` exchanges the two halves. -/
lemma exists_rootE (c d : Fin n ⊕ Fin n) (hcd : c ≠ d) :
    ∃ E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k, IsSpMat E ∧ E * E = 0 ∧
      E.mulVec (Pi.single d 1) = Pi.single c 1 ∧
      ∀ x y, E x y ≠ 0 → (x = c ∧ y = d) ∨ (x = d.swap ∧ y = c.swap) := by
  classical
  have h0 : ∀ a b : Fin n, a ≠ b → (Matrix.single a b (1 : k)) * Matrix.single a b 1 = 0 :=
    fun a b hab => by
      ext x y
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1 h2 <;> first | exact absurd (h2.1.trans h1.2.symm) hab | simp
  rcases d with i | i <;> rcases c with j | j
  · have hij : j ≠ i := fun h => hcd (by rw [h])
    refine ⟨spMat (Matrix.single j i 1) 0 0, isSpMat_spMat _ _ _ (by simp) (by simp), ?_, ?_, ?_⟩
    · simp [spMat, Matrix.fromBlocks_multiply, h0 _ _ hij, h0 _ _ hij.symm]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x <;>
        simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y <;> simp_all [spMat, Matrix.single_apply, eq_comm]
  · refine ⟨spMat 0 0 (if i = j then Matrix.single i i 1 else
      Matrix.single j i 1 + Matrix.single i j 1), isSpMat_spMat _ _ _ (by simp) ?_, ?_, ?_, ?_⟩
    · split_ifs <;> simp [Matrix.transpose_add, add_comm]
    · simp [spMat, Matrix.fromBlocks_multiply]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x
      · simp [spMat, Matrix.col]
      · by_cases hij : i = j
        · subst hij
          simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
        · simp [spMat, Matrix.col, hij, Matrix.single_apply, Pi.single_apply, eq_comm]
    · intro x y hxy
      by_cases hij : i = j
      · subst hij
        rcases x with x | x <;> rcases y with y | y <;> simp_all [spMat, Matrix.single_apply, eq_comm]
      · rcases x with x | x <;> rcases y with y | y <;> simp [spMat, hij, Matrix.single_apply] at hxy ⊢
        by_cases h1 : j = x ∧ i = y
        · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
        · by_cases h2 : i = x ∧ j = y
          · exact Or.inr ⟨h2.1.symm, h2.2.symm⟩
          · simp [h1, h2] at hxy
  · refine ⟨spMat 0 (if i = j then Matrix.single i i 1 else
      Matrix.single j i 1 + Matrix.single i j 1) 0, isSpMat_spMat _ _ _ ?_ (by simp), ?_, ?_, ?_⟩
    · split_ifs <;> simp [Matrix.transpose_add, add_comm]
    · simp [spMat, Matrix.fromBlocks_multiply]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x
      · by_cases hij : i = j
        · subst hij
          simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
        · simp [spMat, Matrix.col, hij, Matrix.single_apply, Pi.single_apply, eq_comm]
      · simp [spMat, Matrix.col]
    · intro x y hxy
      by_cases hij : i = j
      · subst hij
        rcases x with x | x <;> rcases y with y | y <;> simp_all [spMat, Matrix.single_apply, eq_comm]
      · rcases x with x | x <;> rcases y with y | y <;> simp [spMat, hij, Matrix.single_apply] at hxy ⊢
        by_cases h1 : j = x ∧ i = y
        · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
        · by_cases h2 : i = x ∧ j = y
          · exact Or.inr ⟨h2.1.symm, h2.2.symm⟩
          · simp [h1, h2] at hxy
  · have hij : j ≠ i := fun h => hcd (by rw [h])
    refine ⟨spMat (-Matrix.single i j 1) 0 0, isSpMat_spMat _ _ _ (by simp) (by simp), ?_, ?_, ?_⟩
    · simp [spMat, Matrix.fromBlocks_multiply, h0 _ _ hij, h0 _ _ hij.symm]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x <;>
        simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y <;> simp_all [spMat, Matrix.single_apply, eq_comm]

open Classical in
omit [IsAlgClosed k] in
/-- A subspace stable under the torus contains a standard basis vector, if nonzero. -/
lemma exists_single_mem [IsAlgClosed k] (W : Submodule k (Fin n ⊕ Fin n → k))
    (hT : ∀ (u : Fin n → kˣ), ∀ w ∈ W, (fun x => spDiag u x * w x) ∈ W) :
    ∀ m : ℕ, ∀ w ∈ W, w ≠ 0 → (Finset.univ.filter fun x => w x ≠ 0).card ≤ m →
      ∃ a, (Pi.single a 1 : Fin n ⊕ Fin n → k) ∈ W := by
  classical
  intro m
  induction m with
  | zero =>
    intro w _ hw hcard
    exfalso
    apply hw
    have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    ext x
    by_contra hx
    have hx' : x ∈ Finset.univ.filter fun x => w x ≠ 0 := by simpa using hx
    rw [h0] at hx'
    simp at hx'
  | succ m ih =>
    intro w hwW hw hcard
    by_cases h : ∃ a b, a ≠ b ∧ w a ≠ 0 ∧ w b ≠ 0
    · obtain ⟨a, b, hab, ha, hb⟩ := h
      obtain ⟨u, hu⟩ := exists_spTorusDiag_ne (k := k) hab
      have hw' : ((fun x => spDiag u x * w x) - spDiag u b • w) ∈ W :=
        W.sub_mem (hT u w hwW) (W.smul_mem _ hwW)
      have hsub : (Finset.univ.filter fun x => ((fun x => spDiag u x * w x) -
          spDiag u b • w) x ≠ 0) ⊆ (Finset.univ.filter fun x => w x ≠ 0) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hx ⊢
        intro h0; apply hx; rw [h0]; ring
      have hbn : b ∈ Finset.univ.filter fun x => w x ≠ 0 := by simpa using hb
      have hbn' : b ∉ Finset.univ.filter fun x => ((fun x => spDiag u x * w x) -
          spDiag u b • w) x ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, not_not]
        ring
      have hlt := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset hsub).2 ⟨b, hbn, hbn'⟩)
      refine ih _ hw' ?_ (by omega)
      intro h0
      have := congrFun h0 a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      have : (spDiag u a - spDiag u b) * w a = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · exact hu (sub_eq_zero.1 h)
      · exact ha h
    · push Not at h
      obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hw (funext hcon)
      refine ⟨a, ?_⟩
      have : (Pi.single a 1 : Fin n ⊕ Fin n → k) = (w a)⁻¹ • w := by
        ext x
        by_cases hx : x = a
        · subst hx; simp [ha]
        · have : w x = 0 := h a x (Ne.symm hx) ha
          simp [hx, this]
      rw [this]; exact W.smul_mem _ hwW

omit [IsAlgClosed k] in
/-- A nonzero subspace stable under the torus and the root elements is everything. -/
lemma eq_top_of_stable [IsAlgClosed k] (W : Submodule k (Fin n ⊕ Fin n → k))
    (hT : ∀ (u : Fin n → kˣ), ∀ w ∈ W, (fun x => spDiag u x * w x) ∈ W)
    (hR : ∀ c d, c ≠ d → (Pi.single d 1 : Fin n ⊕ Fin n → k) ∈ W →
      (Pi.single c 1 : Fin n ⊕ Fin n → k) ∈ W) (hne : W ≠ ⊥) : W = ⊤ := by
  classical
  obtain ⟨w, hwW, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, ha⟩ := exists_single_mem W hT _ w hwW hw le_rfl
  have hall : ∀ c, (Pi.single c 1 : Fin n ⊕ Fin n → k) ∈ W := fun c => by
    by_cases hc : c = a
    · subst hc; exact ha
    · exact hR c a hc ha
  rw [eq_top_iff]
  intro v _
  have : v = ∑ c, v c • (Pi.single c 1 : Fin n ⊕ Fin n → k) := by
    ext x; simp [Pi.single_apply]
  rw [this]
  exact W.sum_mem fun c _ => W.smul_mem _ (hall c)

variable (k n) in
/-- **`Sp_{2n}°` is reductive** (in every characteristic): the natural module is irreducible,
hence semisimple, for the points of `Sp°`. -/
theorem isReductive_spConn :
    IsReductive k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k)) := by
  classical
  refine isReductive_of_semisimple_natural (spConnIdeal (Fin n) k) ?_
  intro W hW
  have hstab : ∀ g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k,
      KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (spConnIdeal (Fin n) k) (GLHopf.glPoint g) →
      ∀ w ∈ W, (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k).mulVec w ∈ W := by
    intro g hg w hw
    have h := hW _ hg w hw
    have hM : pointMatrix (GLHopf.glPoint g) =
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) := by
      have := congrArg (fun h : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k =>
        (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k)) (GLHopf.pointsEquiv_glPoint g)
      exact this
    rwa [hM] at h
  by_cases hbot : W = ⊥
  · exact ⟨⊤, by rw [hbot]; exact isCompl_bot_top, fun g _ w _ => Submodule.mem_top⟩
  · have htop : W = ⊤ := by
      refine eq_top_of_stable W ?_ ?_ hbot
      · intro u w hw
        have hk : KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (spConnIdeal (Fin n) k)
            (GLHopf.glPoint (spTorusDiag u)) := fun x hx =>
          kills_wtTorusIdeal_of_diagonal (spTorusDiag u)
            (fun a b hab => by simp [Matrix.diagonal_apply_ne _ hab])
            (fun i => by simp [spDiag]) x (spConnIdeal_le_spTorusIdeal k n hx)
        have := hstab _ hk w hw
        have e : Matrix.diagonal (spDiag u) *ᵥ w = fun x => spDiag u x * w x := by
          ext x; simp [Matrix.mulVec_diagonal]
        rw [coe_spTorusDiag, e] at this
        exact this
      · intro c d hcd hd
        obtain ⟨E, hE, h2, hEd, -⟩ := exists_rootE (k := k) c d hcd
        have hk : KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (spConnIdeal (Fin n) k)
            (GLHopf.glPoint (rootElem E h2 1)) := fun x hx =>
          rootElem_kills_spConnIdeal hE h2 1 hx
        have := hstab _ hk _ hd
        rw [coe_rootElem, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, hEd] at this
        have h3 := W.sub_mem this hd
        simpa using h3
    exact ⟨⊥, by rw [htop]; exact isCompl_top_bot, fun g _ w hw => by
      rw [Submodule.mem_bot] at hw ⊢; subst hw; simp⟩

end Reductive

end GroupScheme
end AlgebraicGeometry

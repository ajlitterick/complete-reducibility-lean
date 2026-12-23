/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.Folding
import CompleteReducibility.SimplyConnectedTypes
import CompleteReducibility.CitedExistence

/-!
# The types `F₄` and `G₂`, and the existence of all simply connected groups

* `exists_folding`: let `G` be a simply connected group of type `s`, and `τ` a symmetry of the Dynkin diagram whose orbits consist of pairwise orthogonal roots. If the
  Cartan matrix of `s` folds along `τ` to that of `t`, then `G` has an automorphism `σ`, of order dividing that of `τ`, such that `(G^σ)°` is reductive of type `t`.
* `f4FoldingOfE6`: `F₄` is the type of the fixed points of an involution of a group of type `E₆`.
* `exists_isSimplyConnectedOfType_F4`, `exists_isSimplyConnectedOfType_G2`: simply connected groups of the types `F₄` and `G₂`, from `E₆` and `D₄`.
* `simplyConnectedGroupExists`: **the existence theorem**, for simply connected simple groups.

The field `k` is algebraically closed, of any characteristic.
-/

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic

universe u

namespace AlgebraicGeometry
namespace GroupScheme


variable (k : Type u) [Field k] [IsAlgClosed k]

variable {k} in
/-- **Folding a simply connected group along a symmetry of its Dynkin diagram.** -/
theorem exists_folding {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] {s t : SimpleDynkinType} (hA : IsSimplyConnectedOfType k A s)
    (τ : Fin s.rank ≃ Fin s.rank) (q : Fin s.rank → Fin t.rank) (hτ : ∀ i j, s.cartanMatrix (τ i) (τ j) = s.cartanMatrix i j) (hq : Function.Surjective q)
    (hqτ : ∀ i, q (τ i) = q i) (htrans : ∀ i j, q i = q j → ∃ n : ℕ, τ^[n] i = j) (horth : ∀ i j, q i = q j → i ≠ j → s.cartanMatrix i j = 0)
    (hdet : t.cartanMatrix.det ≠ 0) (hoff : ∀ c d, c ≠ d → t.cartanMatrix c d ≤ 0)
    (hcart : ∀ i d, t.cartanMatrix (q i) d = ∑ j ∈ Finset.univ.filter (fun j => q j = d), s.cartanMatrix i j) :
    ∃ σ : A →ₐc[k] A, (∀ m, (∀ i, τ^[m] i = i) → ∀ a, σ^[m] a = a) ∧ IsConnectedReductiveOfType k (A ⧸ fixedIdentityIdeal σ) t := by
  classical
  obtain ⟨⟨_, hred, I, _, _, hT, -⟩, hall⟩ := hA
  obtain ⟨⟨b, e, he⟩, hsc⟩ := hall inferInstance hred I inferInstance inferInstance hT
  have := finite_rootSet_subtype I hT
  have hC : ∀ i j : b.support, s.cartanMatrix (e.symm i) (e.symm j) = b.cartanMatrix i j := fun i j => by
    rw [← he, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hC' : ∀ i j : b.support, s.cartanMatrix (e.symm i) (e.symm j) = (weylRootDatum I hred hT).coroot j.1.1 i.1.1 := fun i j => by
    rw [hC, RootPairing.Base.cartanMatrix_eq_pairing]; rfl
  obtain ⟨D, hD⟩ := exists_baseIso (b := b) (b' := b) hsc hsc (e.symm.trans (τ.trans e)) fun i j => by
    rw [← hC, ← hC]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hτ]
  have hDe : ∀ i, e.symm (D.e i) = τ (e.symm i) := fun i => by rw [hD]; simp
  have hDn : ∀ (n : ℕ) i, e.symm (D.e^[n] i) = τ^[n] (e.symm i) := fun n => by
    induction n with
    | zero => exact fun i => rfl
    | succ n ih => intro i; rw [Function.iterate_succ_apply, ih, hDe, Function.iterate_succ_apply]
  have hfold : IsFold D (fun i => q (e.symm i)) :=
    { surj := hq.comp e.symm.surjective
      q_e := fun i => by rw [hDe, hqτ]
      trans := fun i j h => by
        obtain ⟨n, hn⟩ := htrans _ _ h
        exact ⟨n, e.symm.injective (by rw [hDn, hn])⟩
      orth := fun i j h hij => by rw [← hC']; exact horth _ _ h fun h' => hij (e.symm.injective h') }
  obtain ⟨P⟩ := Pinning.nonempty b
  obtain ⟨σ, hσ⟩ := exists_isGraphAut hsc P D
  refine ⟨σ, fun m hm => hσ.iterate_eq hsc fun i => e.symm.injective (by rw [hDn, hm]), ?_⟩
  have hss := eq_zero_of_coroot_eq_zero_of_isSimplyConnected I hred hT hsc
  have hredH := hfold.isReductive P hσ hss
  obtain ⟨c, hc, hpos, hcD⟩ := exists_regular_fixedCochar (b := b) hss D
  obtain ⟨I', i1, i2, hT', hS⟩ := exists_maxTorus_of_regular hred hT hredH hc hpos.isRegularCochar
    (cocharFactorsThrough_fixedIdentityIdeal σ c (hσ.cocharEval_fixed hc hcD))
  have hle : I ≤ I'.comap (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) := fun a ha =>
    mem_of_forall_killsIdeal (k := k) I' fun h hh => (hS h).1 hh a ha
  refine ⟨inferInstance, hredH, I', i1, i2, hT', hfold.isOfDynkinType P hσ hle hredH hT' hS hsc hdet hoff fun i d => ?_⟩
  rw [hcart]
  refine Finset.sum_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h) (fun j hj => ⟨e.symm j, ?_, e.apply_symm_apply j⟩) fun j _ => ?_
  · simpa using hj
  · simpa using hj
  · rw [← hC', Equiv.symm_apply_apply]

/-- The symmetry of the diagram of type `E₆`. -/
def symmE6 : Fin 6 ≃ Fin 6 where
  toFun := ![5, 1, 4, 3, 2, 0]
  invFun := ![5, 1, 4, 3, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- The orbits of `symmE6`, indexed by the nodes of the diagram of type `F4`. -/
def foldOrbitE6 : Fin 6 → Fin 4 := ![3, 0, 2, 1, 2, 3]

/-- The Cartan matrix of type `E₆`, as a function. -/
def cartanE6 : Fin 6 → Fin 6 → ℤ := SimpleDynkinType.E6.cartanMatrix

/-- The Cartan matrix of type `F4`, as a function. -/
def cartanF4 : Fin 4 → Fin 4 → ℤ := SimpleDynkinType.F4.cartanMatrix

private theorem orbitE6_cartan : (∀ i j : Fin 6, cartanE6 (symmE6 i) (symmE6 j) = cartanE6 i j) ∧
    (∀ i j : Fin 6, foldOrbitE6 i = foldOrbitE6 j → i ≠ j → cartanE6 i j = 0) ∧ (∀ c d : Fin 4, c ≠ d → cartanF4 c d ≤ 0) ∧
    ∀ (i : Fin 6) (d : Fin 4), cartanF4 (foldOrbitE6 i) d = ∑ j ∈ Finset.univ.filter (fun j => foldOrbitE6 j = d), cartanE6 i j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **`F₄` by folding `E₆`**, in every characteristic. -/
theorem f4FoldingOfE6 : F4FoldingOfE6 k := by
  obtain ⟨A, i1, i2, i3, hA⟩ := exists_isSimplyConnectedOfType_E6 k
  obtain ⟨σ, h1, h2⟩ := exists_folding (t := .F4) hA symmE6 foldOrbitE6 orbitE6_cartan.1
    (show Function.Surjective foldOrbitE6 by decide) (show ∀ i : Fin 6, foldOrbitE6 (symmE6 i) = foldOrbitE6 i by decide)
    (fun i j h => by
      have h1 : ∀ i j : Fin 6, foldOrbitE6 i = foldOrbitE6 j → i = j ∨ symmE6 i = j := by decide
      rcases h1 i j h with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
    orbitE6_cartan.2.1 SimpleDynkinType.isUnit_det_cartanMatrixF4.ne_zero orbitE6_cartan.2.2.1 orbitE6_cartan.2.2.2
  exact ⟨A, i1, i2, i3, σ, hA.1, h1 2 (show ∀ i : Fin 6, symmE6 (symmE6 i) = i by decide), h2⟩

/-- Type `F₄`. -/
theorem exists_isSimplyConnectedOfType_F4 :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E .F4 := by
  obtain ⟨A, i1, i2, i3, σ, -, -, h⟩ := f4FoldingOfE6 k
  exact exists_isSimplyConnectedOfType h

/-- A symmetry of order three of the diagram of type `D₄`. -/
def symmD4 : Fin 4 ≃ Fin 4 where
  toFun := ![2, 1, 3, 0]
  invFun := ![3, 1, 0, 2]
  left_inv := by decide
  right_inv := by decide

/-- The orbits of `symmD4`, indexed by the nodes of the diagram of type `G2`. -/
def foldOrbitD4 : Fin 4 → Fin 2 := ![1, 0, 1, 1]

/-- The Cartan matrix of type `D₄`, as a function. -/
def cartanD4 : Fin 4 → Fin 4 → ℤ := (SimpleDynkinType.D 4).cartanMatrix

/-- The Cartan matrix of type `G2`, as a function. -/
def cartanG2 : Fin 2 → Fin 2 → ℤ := SimpleDynkinType.G2.cartanMatrix

private theorem orbitD4_cartan : (∀ i j : Fin 4, cartanD4 (symmD4 i) (symmD4 j) = cartanD4 i j) ∧
    (∀ i j : Fin 4, foldOrbitD4 i = foldOrbitD4 j → i ≠ j → cartanD4 i j = 0) ∧ (∀ c d : Fin 2, c ≠ d → cartanG2 c d ≤ 0) ∧
    ∀ (i : Fin 4) (d : Fin 2), cartanG2 (foldOrbitD4 i) d = ∑ j ∈ Finset.univ.filter (fun j => foldOrbitD4 j = d), cartanD4 i j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Type `G₂`, by folding `D₄`. -/
theorem exists_isSimplyConnectedOfType_G2 :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E .G2 := by
  obtain ⟨A, i1, i2, i3, hA⟩ := exists_isSimplyConnectedOfType_D k 4 le_rfl
  obtain ⟨σ, -, h2⟩ := exists_folding (t := .G2) hA symmD4 foldOrbitD4 orbitD4_cartan.1
    (show Function.Surjective foldOrbitD4 by decide) (show ∀ i : Fin 4, foldOrbitD4 (symmD4 i) = foldOrbitD4 i by decide)
    (fun i j h => by
      have h1 : ∀ i j : Fin 4, foldOrbitD4 i = foldOrbitD4 j → i = j ∨ symmD4 i = j ∨ symmD4 (symmD4 i) = j := by decide
      rcases h1 i j h with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩)
    orbitD4_cartan.2.1 SimpleDynkinType.isUnit_det_cartanMatrixG2.ne_zero orbitD4_cartan.2.2.1 orbitD4_cartan.2.2.2
  exact exists_isSimplyConnectedOfType h2

/-- **The existence theorem for simply connected simple groups**, over any algebraically closed field. -/
theorem simplyConnectedGroupExists : SimplyConnectedGroupExists k := by
  intro t ht
  cases t with
  | A n => exact exists_isSimplyConnectedOfType_A k n
  | B n => exact exists_isSimplyConnectedOfType_B k n (le_trans (by norm_num) (show 2 ≤ n from ht))
  | C n => exact exists_isSimplyConnectedOfType_C k n (le_trans (by norm_num) (show 3 ≤ n from ht))
  | D n => exact exists_isSimplyConnectedOfType_D k n ht
  | E6 => exact exists_isSimplyConnectedOfType_E6 k
  | E7 => exact exists_isSimplyConnectedOfType_E7 k
  | E8 => exact exists_isSimplyConnectedOfType_E8 k
  | F4 => exact exists_isSimplyConnectedOfType_F4 k
  | G2 => exact exists_isSimplyConnectedOfType_G2 k

end GroupScheme
end AlgebraicGeometry

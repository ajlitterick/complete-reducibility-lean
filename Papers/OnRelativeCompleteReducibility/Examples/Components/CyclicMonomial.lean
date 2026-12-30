import Papers.OnRelativeCompleteReducibility.Examples.Components.CyclicOpposition
import AlgGroups.Structure.MatrixGroup.BlockShift
import Papers.OnRelativeCompleteReducibility.Opposition.Basic
import AlgGroups.Structure.Classical.GLInSp
import AlgGroups.Structure.Classical.Linear
import CompleteReducibility.KempfConsequences

/-!
# The cyclic monomial group in Example 2.3

Realise the group over an algebraically closed field as a reduced closed
subgroup of GL on any nonempty cyclic index set Fin n. Products of entries
on distinct cyclic diagonals vanish, a condition that survives taking
Zariski closure. This identifies the points and forces every connected
reduced subgroup into the diagonal torus. We verify reductivity, classify
the cocharacters and prove that each parabolic equals its own Levi.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.CyclicOpposition

variable {k : Type u} [Field k]

section Matrices

variable {n : ℕ} [NeZero n]

/-- Singleton blocks with labels in the cyclic group. -/
abbrev matrices (k : Type u) [Field k] (n : ℕ) [NeZero n] :=
  BlockShift.matrices k (id : Fin n → Fin n)

lemma monomial_mem_matrices (d : Fin n → kˣ) (r : Fin n) :
    GL.monomialMatrix d (Equiv.addRight r) ∈ matrices k n := by
  refine ⟨r, fun i j h => ?_⟩
  rw [GL.monomialMatrix_apply, ite_eq_right]
  exact fun he => (h he).elim

lemma exists_monomial_of_mem_matrices {g : Matrix.GeneralLinearGroup (Fin n) k}
    (hg : g ∈ matrices k n) :
    ∃ (d : Fin n → kˣ) (r : Fin n), g = GL.monomialMatrix d (Equiv.addRight r) := by
  obtain ⟨r, hr⟩ := hg
  have hn (i : Fin n) : g.val i (i + r) ≠ 0 := by
    obtain ⟨j, hj⟩ := BlockShift.row_ne_zero g i
    rwa [show i + r = j from by_contra fun h => hj (hr i j h)]
  refine ⟨fun i => Units.mk0 _ (hn i), r, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  rw [GL.monomialMatrix_apply]
  split
  · rename_i h
    subst j
    rfl
  · exact hr _ _ ‹_›

end Matrices

variable {n : ℕ} [NeZero n]

/-- The Hopf ideal of the reduced closure of the cyclic monomial group. -/
noncomputable abbrev cyclicIdeal (k : Type u) [Field k] (n : ℕ) [NeZero n] :=
  BlockShift.ideal k (id : Fin n → Fin n)

/-- The k-points of the closure are precisely the original matrices. -/
theorem kills_cyclicIdeal_iff (x : WithConv (GLHopf k (Fin n) →ₐ[k] k)) :
    KillsIdeal k _ (cyclicIdeal k n) x ↔ GLHopf.pointsEquiv k k _ x ∈ matrices k n :=
  BlockShift.kills_ideal_iff x

variable [IsAlgClosed k]

/-- The diagonal torus lies in the cyclic monomial group. -/
theorem cyclicIdeal_le_glTorusIdeal : cyclicIdeal k n ≤ glTorusIdeal k n :=
  BlockShift.ideal_le_wtTorusIdeal id (isLinearSplit_gl k n).closure_eq

/-- Every connected reduced closed subgroup lies in the diagonal torus.
The diagonal entries survive because the subgroup contains the identity. -/
theorem glTorusIdeal_le_of_cyclicIdeal_le (I : Ideal (GLHopf k (Fin n))) [I.IsHopfIdeal k]
    [I.IsPrime] (hI : cyclicIdeal k n ≤ I) : glTorusIdeal k n ≤ I := by
  have : IsDomain (GLHopf k (Fin n) ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr inferInstance
  refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
  rw [← glPoint_pointsEquiv x]
  refine (isLinearSplit_gl k n).torus_of_diagonal _ (Subgroup.mem_top _) fun i j hij => ?_
  rw [pointsEquiv_apply_entry]
  exact hx _ (BlockShift.glX_mem_of_prime I hI hij)

/-- The cyclic monomial group is reductive in every characteristic.
It is the singleton-block case of the shift group construction. -/
theorem cyclic_isReductive :
    IsReductive k (Spec[k] (GLHopf k (Fin n) ⧸ cyclicIdeal k n)) :=
  BlockShift.reductive k id

/-- The diagonal cocharacter of the cyclic monomial group. -/
noncomputable def weights (k : Type u) [Field k] [IsAlgClosed k] (w : Fin n → ℤ) :
    Cocharacter k (Spec[k] (GLHopf k (Fin n) ⧸ cyclicIdeal k n)) :=
  cocharOfWeightsWt w w (w := glWeights n)
    (fun i => by simp [glWeights, ClassicalRoots.eps, Pi.single_apply, mul_ite]) _ cyclicIdeal_le_glTorusIdeal

/-- Every cocharacter is diagonal, without any conjugation. -/
theorem exists_weights (c : Cocharacter k (Spec[k] (GLHopf k (Fin n) ⧸ cyclicIdeal k n))) :
    ∃ w : Fin n → ℤ, c = weights k w := by
  let J := cyclicIdeal k n
  let γ := cocharOfQuotient J c
  let I := RingHom.ker (cocharBialgHom γ).toAlgHom.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  have hI : J ≤ I := by
    intro a ha
    change (cocharBialgHom (cocharOfQuotient J c)).toAlgHom a = 0
    rw [cocharBialgHom_toAlgHom, cocharAlg_cocharOfQuotient,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hT := glTorusIdeal_le_of_cyclicIdeal_le I hI
  have hc : CocharFactorsThrough ((glTorusIdeal k n).map (Ideal.Quotient.mk J)) c := by
    change (glTorusIdeal k n).map (Ideal.Quotient.mk J) ≤ RingHom.ker (cocharAlg k c).toRingHom
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    have h : (cocharBialgHom (cocharOfQuotient J c)).toAlgHom a = 0 := hT ha
    rw [cocharBialgHom_toAlgHom, cocharAlg_cocharOfQuotient] at h
    exact h
  obtain ⟨y, he⟩ := FlagParabolics.exists_eq_cocharOfWeightsWt
    (isLinearSplit_gl k n).closure_eq J cyclicIdeal_le_glTorusIdeal c hc
  refine ⟨y, ?_⟩
  have h : (fun i => ∑ l, y l * glWeights n i l) = y := by
    funext i
    simp [glWeights, ClassicalRoots.eps, Pi.single_apply, mul_ite]
  rw [he]
  unfold cocharOfWeightsWt weights
  simp only [cocharOfWeightsWt, h]
  rfl

/-- The coordinate algebra of the cyclic monomial group on n letters. -/
abbrev Coord (k : Type u) [Field k] (n : ℕ) [NeZero n] :=
  GLHopf k (Fin n) ⧸ cyclicIdeal k n

/-- View a k-point as an invertible matrix. -/
noncomputable def matrixOf (x : Points (Spec[k] (Coord k n)) (baseSpec k)) :
    Matrix.GeneralLinearGroup (Fin n) k :=
  GLHopf.pointsEquiv k k _ (kPointsPullHom (k := k)
    (Bialgebra.Quotient.mkBialgHom (cyclicIdeal k n)) (Spec.mapMulEquiv.symm x))

omit [IsAlgClosed k] in
theorem matrixOf_mem (x : Points (Spec[k] (Coord k n)) (baseSpec k)) :
    matrixOf x ∈ matrices k n :=
  (kills_cyclicIdeal_iff _).mp (killsIdeal_kPointsPullHom_mk _ _)

omit [IsAlgClosed k] in
theorem exists_matrixOf {g : Matrix.GeneralLinearGroup (Fin n) k} (hg : g ∈ matrices k n) :
    ∃ x : Points (Spec[k] (Coord k n)) (baseSpec k), matrixOf x = g := by
  obtain ⟨x, hx⟩ := exists_kPointsPullHom_mk_eq (cyclicIdeal k n)
    (killsIdeal_matrixGroupIdeal_of_mem hg)
  refine ⟨Spec.mapMulEquiv x, ?_⟩
  rw [matrixOf, MulEquiv.symm_apply_apply, hx, GLHopf.pointsEquiv_glPoint]

theorem mem_parabolic_weights_iff (w : Fin n → ℤ) (x : Points (Spec[k] (Coord k n)) (baseSpec k)) :
    x ∈ dynamicParabolic k (Coord k n) (weights k w) ↔
      GL.ofMatrix k (matrixOf x) ∈ dynamicParabolic k (GLHopf k _) (GL.cocharOfWeights k w) := by
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Coord k n) (T := k)).surjective x
  simp only [matrixOf, MulEquiv.symm_apply_apply, GL.ofMatrix, MulEquiv.trans_apply]
  rw [← killsIdeal_parabolic_iff_mem, weights, cocharOfWeightsWt,
    ← map_mk_dynamicParabolicIdeal, killsIdeal_map_mk_iff, killsIdeal_parabolic_iff_mem]

theorem mem_levi_weights_iff (w : Fin n → ℤ) (x : Points (Spec[k] (Coord k n)) (baseSpec k)) :
    x ∈ dynamicLevi k (Coord k n) (weights k w) ↔
      GL.ofMatrix k (matrixOf x) ∈ dynamicLevi k (GLHopf k _) (GL.cocharOfWeights k w) := by
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Coord k n) (T := k)).surjective x
  simp only [matrixOf, MulEquiv.symm_apply_apply, GL.ofMatrix, MulEquiv.trans_apply]
  rw [← killsIdeal_levi_iff_mem, weights, cocharOfWeightsWt,
    ← map_mk_dynamicLeviIdeal, killsIdeal_map_mk_iff, killsIdeal_levi_iff_mem]

/-- All R-parabolics in the cyclic monomial group are their own Levis. -/
theorem parabolic_eq_dynamicLevi (c : Cocharacter k (Spec[k] (Coord k n))) :
    dynamicParabolic k (Coord k n) c = dynamicLevi k (Coord k n) c := by
  obtain ⟨w, rfl⟩ := exists_weights c
  ext x
  obtain ⟨d, r, he⟩ := exists_monomial_of_mem_matrices (matrixOf_mem x)
  rw [mem_parabolic_weights_iff, mem_levi_weights_iff, he,
    GL.monomial_mem_dynamicParabolic_iff, GL.monomial_mem_dynamicLevi_iff]

theorem neg_eq_self (c : Cocharacter k (Spec[k] (Coord k n))) :
    dynamicParabolic k (Coord k n) c.neg = dynamicParabolic k (Coord k n) c := by
  rw [parabolic_eq_dynamicLevi, dynamicLevi_neg, ← parabolic_eq_dynamicLevi]

end AlgebraicGeometry.GroupScheme.CyclicOpposition

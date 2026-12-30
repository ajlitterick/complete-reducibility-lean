import Papers.OnRelativeCompleteReducibility.GL.Weights.Support
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitLifting

/-!
# Relative complete reducibility for closed diagonal subgroups

The allowable integer weights form an additive subgroup, with membership
defined on the universal point. Over a field, every cocharacter of a
closed diagonal subgroup has this form. The support criterion uses exactly
these weights, including over finite fields.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme
namespace «GL»

section Ring

variable (R : Type u) [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

/-- Addition of weights is pointwise multiplication on the universal point. -/
theorem cocharOfWeights_hom_add (w v : n → ℤ) :
    (cocharOfWeights R (w + v)).hom =
      (cocharOfWeights R w).hom * (cocharOfWeights R v).hom := by
  have he (u : n → ℤ) :
      (GLHopf.pointsEquiv R (GmHopf R) n (toConv (cocharAlg R (cocharOfWeights R u)))).val =
        Matrix.diagonal fun i => LaurentPolynomial.T (u i) := by
    simpa using matrix_cocharOfWeights (AlgHom.id R (GmHopf R)) u
  rw [← mapMulEquiv_cocharAlg, ← mapMulEquiv_cocharAlg, ← mapMulEquiv_cocharAlg, ← map_mul]
  apply congrArg Spec.mapMulEquiv
  apply (GLHopf.pointsEquiv R (GmHopf R) n).injective
  apply Units.ext
  simp only [map_mul, Units.val_mul, he, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => LaurentPolynomial.T_add _ _)

theorem cocharOfWeights_hom_zero :
    (cocharOfWeights R (0 : n → ℤ)).hom = 1 := by
  apply mul_left_cancel (a := (cocharOfWeights R (0 : n → ℤ)).hom)
  rw [← cocharOfWeights_hom_add, add_zero, mul_one]

theorem cocharOfWeights_hom_neg (w : n → ℤ) :
    (cocharOfWeights R (-w)).hom = (cocharOfWeights R w).hom⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cocharOfWeights_hom_add, neg_add_cancel, cocharOfWeights_hom_zero]

variable {R} (K : ClosedSubgroupScheme (Spec[R] (GLHopf R n)))

/-- Diagonal cocharacters factoring through K. This definition also
works when K is not contained in the diagonal torus. -/
def allowedWeights : AddSubgroup (n → ℤ) where
  carrier := {w | (cocharOfWeights R w).hom ∈ K.pointsSubgroup (Gm R)}
  zero_mem' := by
    rw [Set.mem_ofPred, cocharOfWeights_hom_zero]
    exact Subgroup.one_mem _
  add_mem' := by
    intro w v hw hv
    rw [Set.mem_ofPred, cocharOfWeights_hom_add]
    exact Subgroup.mul_mem _ hw hv
  neg_mem' := by
    intro w hw
    rw [Set.mem_ofPred, cocharOfWeights_hom_neg]
    exact Subgroup.inv_mem _ hw

theorem mem_allowedWeights_iff (w : n → ℤ) :
    w ∈ allowedWeights K ↔ ∃ c : Cocharacter R K.carrier, K.cocharacter R c = cocharOfWeights R w :=
  (K.exists_cocharacter_iff_hom_mem _).symm

end Ring

variable {k : Type u} [Field k] {n : ℕ}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
  {H P : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k))}

theorem diagonalSubgroup_weights (hK : K ≤ diagonalTorus k n) (c : Cocharacter k K.carrier) :
    ∃ w ∈ allowedWeights K, K.cocharacter k c = cocharOfWeights k w := by
  obtain ⟨d, hd⟩ := ((diagonalTorus k n).exists_cocharacter_iff_hom_mem _).mpr
    (ClosedSubgroupScheme.pointsSubgroup_mono hK _
      ((K.exists_cocharacter_iff_hom_mem _).mp ⟨c, rfl⟩))
  obtain ⟨w, hw⟩ := diagonalTorus_weights d
  have he := hd.symm.trans hw
  exact ⟨w, (mem_allowedWeights_iff _ _).mpr ⟨c, he⟩, he⟩

theorem diagonalSubgroup_parabolic_iff (hK : K ≤ diagonalTorus k n) :
    IsRelativeRParabolic k _ K P ↔
      ∃ w ∈ allowedWeights K, P = dynamicParabolic k _ (cocharOfWeights k w) := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨w, hw, he⟩ := diagonalSubgroup_weights hK c
    exact ⟨w, hw, by rw [he]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := (mem_allowedWeights_iff _ _).mp hw
    exact ⟨c, by rw [hc]⟩

/-- In a diagonal subgroup an allowed parabolic determines its
diagonal Levi, so the original cocharacter suffices. -/
theorem diagonalSubgroup_relativeCR_iff (hK : K ≤ diagonalTorus k n) :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ w ∈ allowedWeights K, H ≤ dynamicParabolic k _ (cocharOfWeights k w) →
        H ≤ dynamicLevi k _ (cocharOfWeights k w) := by
  constructor
  · intro h w hw hp
    obtain ⟨c, hc⟩ := (mem_allowedWeights_iff _ _).mp hw
    obtain ⟨d, he, hd⟩ := h c (hc.symm ▸ hp)
    obtain ⟨v, -, hv⟩ := diagonalSubgroup_weights hK d
    rw [hc, hv] at he
    rw [hv] at hd
    have hl := (parabolic_le_iff_weights v w).mp he.ge
    exact hd.trans ((levi_le_iff_weights v w).mpr fun i j hij =>
      le_antisymm (hl i j hij.le) (hl j i hij.ge))
  · intro h c hp
    obtain ⟨w, hw, he⟩ := diagonalSubgroup_weights hK c
    refine ⟨c, rfl, ?_⟩
    rw [he] at hp ⊢
    exact h w hw hp

/-- In terms of the support graph, every allowed weight nondecreasing
on paths has to be constant along edges. -/
theorem diagonalSubgroup_relativeCR_iff_support (hK : K ≤ diagonalTorus k n) :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ w ∈ allowedWeights K,
        (∀ i j, Relation.ReflTransGen (supportEdge H) i j → w i ≤ w j) →
        ∀ i j, supportEdge H i j → w i = w j := by
  simp only [diagonalSubgroup_relativeCR_iff hK, le_parabolic_iff_reachable, le_levi_iff_support]

end «GL»
end AlgebraicGeometry.GroupScheme

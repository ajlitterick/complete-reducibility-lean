import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviReduction
import Papers.OnRelativeCompleteReducibility.GL.Weights.Support

/-!
# Testing irreducibility in a block Levi of GL

If two systems of weights distinguish the coordinates jointly, every
parabolic containing the two cocharacters has a diagonal representative.
For H with a separating diagonal cocharacter within the blocks,
strong connectivity on each block implies irreducibility in the Levi.
The converse needs only that K contain the diagonal torus.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme
namespace «GL»

variable {k : Type u} [Field k] {n : ℕ}
  {w v : Fin n → ℤ} {H P : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k))}

/-- A separating cocharacter in H is unnecessary for this direction.
Each unreachable pair gives a two-weight obstruction from K. -/
theorem reachable_of_irreducibleInLevi {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
    (hK : diagonalTorus k n ≤ K)
    (hc : H ≤ dynamicLevi k _ (cocharOfWeights k w))
    (hi : IsRelativelyIrreducibleInLevi k _ K H (cocharOfWeights k w)) :
    ∀ i j, w i = w j → Relation.ReflTransGen (supportEdge H) i j := by
  intro i j hw
  by_contra hn
  obtain ⟨a, hh, hi', hj, -⟩ := exists_weights_of_not_reachable H hn
  obtain ⟨d, hd⟩ := (K.exists_cocharacter_iff_hom_mem (cocharOfWeights k a)).mpr
    (ClosedSubgroupScheme.pointsSubgroup_mono hK _
      (((diagonalTorus k n).exists_cocharacter_iff_hom_mem _).mp (diagonalTorus_lift a)))
  have h := (isRelativelyIrreducibleInLevi_iff _ hc).mp hi d
  rw [hd] at h
  have := (levi_le_parabolic_iff_weights w a).mp (h (weights_factor_levi w a) hh) i j hw
  omega

/-- For a coordinate parabolic containing H, paths within each block
force it to contain the entire block Levi. -/
theorem levi_le_of_reachable (a : Fin n → ℤ)
    (h : ∀ i j, w i = w j → Relation.ReflTransGen (supportEdge H) i j)
    (ha : H ≤ dynamicParabolic k _ (cocharOfWeights k a)) :
    dynamicLevi k _ (cocharOfWeights k w) ≤ dynamicParabolic k _ (cocharOfWeights k a) := by
  have hm := (le_parabolic_iff_reachable H a).mp ha
  exact (levi_le_parabolic_iff_weights w a).mpr fun i j he =>
    le_antisymm (hm i j (h i j he)) (hm j i (h j i he.symm))

/-- In a block Levi the full diagonal torus tests each block, over
an arbitrary field. -/
theorem diagonalTorus_irreducibleInLevi_iff (hc : H ≤ dynamicLevi k _ (cocharOfWeights k w)) :
    IsRelativelyIrreducibleInLevi k _ (diagonalTorus k n) H (cocharOfWeights k w) ↔
      ∀ i j, w i = w j → Relation.ReflTransGen (supportEdge H) i j := by
  refine ⟨reachable_of_irreducibleInLevi le_rfl hc, fun h => ?_⟩
  rw [isRelativelyIrreducibleInLevi_iff _ hc]
  intro d _
  obtain ⟨a, ha⟩ := diagonalTorus_weights d
  rw [ha]
  exact levi_le_of_reachable a h

variable [IsAlgClosed k]

/-- The pair of diagonal cocharacters need only separate coordinates
jointly. The parabolic need not contain either of the two Levis. -/
theorem exists_cocharOfWeights_of_separating_pair (hp : IsRParabolic k _ P)
    (hsep : ∀ i j, w i = w j → v i = v j → i = j)
    (hw : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k w) t) ∈ P)
    (hv : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k v) t) ∈ P) :
    ∃ a : Fin n → ℤ, P = dynamicParabolic k _ (cocharOfWeights k a) := by
  obtain ⟨e, rfl, he, he'⟩ : ∃ e : Cocharacter k (Spec[k] (GLHopf k (Fin n))),
      P = dynamicParabolic k _ e ∧ CocharFactorsThrough (dynamicLeviIdeal k _ (cocharOfWeights k w)) e ∧
      CocharFactorsThrough (dynamicLeviIdeal k _ (cocharOfWeights k v)) e :=
    (isRelativeRParabolic_top_iff.mpr hp).exists_cocharacter_in_two_levis
      (cocharOfWeights k w) (cocharOfWeights k v) (weights_factor_levi w v) hw hv
  have ht : CocharFactorsThrough (glTorusIdeal k n) e := by
    rw [cocharFactorsThrough_iff_forall_cocharEval] at he he' ⊢
    intro t
    rw [← glPoint_pointsEquiv (cocharEval (k := k) e t)]
    refine (isLinearSplit_gl k n).torus_of_diagonal _ (Subgroup.mem_top _) fun i j hij => ?_
    rw [pointsEquiv_apply_entry]
    by_cases h : w i = w j
    · exact (killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff v _).mp (he' t) i j
        (fun h' => hij (hsep i j h h'))
    · exact (killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff w _).mp (he t) i j h
  obtain ⟨a, ha⟩ := exists_cocharOfWeights_of_diagonal e ht
  exact ⟨a, congrArg (dynamicParabolic k _) ha⟩

/-- Each block is strongly connected. The acting subgroup is arbitrary. -/
theorem irreducibleInLevi_of_reachable
    (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (hc : H ≤ dynamicLevi k _ (cocharOfWeights k w))
    (hsep : ∀ i j, w i = w j → v i = v j → i = j)
    (hv : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k v) t) ∈ H)
    (h : ∀ i j, w i = w j → Relation.ReflTransGen (supportEdge H) i j) :
    IsRelativelyIrreducibleInLevi k _ K H (cocharOfWeights k w) := by
  rw [isRelativelyIrreducibleInLevi_iff _ hc]
  intro d hd hh
  obtain ⟨a, ha⟩ := exists_cocharOfWeights_of_separating_pair
    (show IsRParabolic k _ _ from ⟨K.cocharacter k d, rfl⟩)
    hsep hd.levi_symm.eval_mem_parabolic (fun t => hh (hv t))
  rw [ha] at hh ⊢
  exact levi_le_of_reachable a h hh

/-- An exact criterion for every K containing the diagonal torus if
H has a separating cocharacter within the blocks. -/
theorem irreducibleInLevi_iff_reachable {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
    (hK : diagonalTorus k n ≤ K)
    (hc : H ≤ dynamicLevi k _ (cocharOfWeights k w))
    (hsep : ∀ i j, w i = w j → v i = v j → i = j)
    (hv : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k v) t) ∈ H) :
    IsRelativelyIrreducibleInLevi k _ K H (cocharOfWeights k w) ↔
      ∀ i j, w i = w j → Relation.ReflTransGen (supportEdge H) i j :=
  ⟨reachable_of_irreducibleInLevi hK hc, irreducibleInLevi_of_reachable K hc hsep hv⟩

/-- Within each block, one matrix for each off-diagonal entry suffices.
The matrix can depend on the entry. This works for every acting K. -/
theorem irreducibleInLevi_of_separating_weights
    (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (hc : H ≤ dynamicLevi k _ (cocharOfWeights k w))
    (hsep : ∀ i j, w i = w j → v i = v j → i = j)
    (hv : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k v) t) ∈ H)
    (hentry : ∀ i j, i ≠ j → w i = w j → ∃ g : Matrix.GeneralLinearGroup (Fin n) k,
      ofMatrix k g ∈ H ∧ g.val i j ≠ 0) :
    IsRelativelyIrreducibleInLevi k _ K H (cocharOfWeights k w) := by
  apply irreducibleInLevi_of_reachable K hc hsep hv
  intro i j he
  by_cases h : j = i
  · subst j
    exact .refl
  · exact .single (hentry j i h he.symm)

end «GL»
end AlgebraicGeometry.GroupScheme

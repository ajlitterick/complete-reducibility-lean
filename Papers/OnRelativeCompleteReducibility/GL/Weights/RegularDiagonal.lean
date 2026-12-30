import Papers.OnRelativeCompleteReducibility.Opposition.Incidence.UniversalTorus
import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightOrder

/-! # Diagonalising a subgroup containing a regular diagonal cocharacter -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- If H contains a maximal torus of K, each cocharacter of K has
a K-conjugate all of whose evaluations lie in H. -/
theorem ContainsMaxTorusOf.exists_conjugate_eval_mem (h : ContainsMaxTorusOf k A K H)
    (c : Cocharacter k K.carrier) :
    ∃ g ∈ K.pointsSubgroup (baseSpec k), ∃ d : Cocharacter k K.carrier,
      K.cocharacter k d = Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) (K.cocharacter k c) ∧
      ∀ t, Spec.mapMulEquiv (cocharEval (K.cocharacter k d) t) ∈ H := by
  obtain ⟨I,hT,ht⟩ := h
  let J := K.identityComponentIdeal k A
  obtain ⟨g,hg⟩ := exists_cocharFactorsThrough_cocharConj_of_le J _
    (cocharFactorsThrough_identityComponentIdeal K c) hT
  obtain ⟨d,hd⟩ := K.exists_conjugate_cocharacter c (K.mem_of_identityComponent_point g)
  refine ⟨_, K.mem_of_identityComponent_point g, d, hd, fun t => ?_⟩
  rw [hd]
  exact ht _ ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hg t)

namespace «GL»

variable {n : ℕ} {J : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
  {w : Fin n → ℤ}

lemma exists_weights_of_eval_regular_levi (hw : Function.Injective w)
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin n))))
    (hc : ∀ t, Spec.mapMulEquiv (cocharEval c t) ∈ dynamicLevi k _ (cocharOfWeights k w)) :
    ∃ v, c = cocharOfWeights k v := by
  apply exists_cocharOfWeights_of_diagonal
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro t
  rw [← glPoint_pointsEquiv (cocharEval (k := k) c t)]
  refine (isLinearSplit_gl k n).torus_of_diagonal _ (Subgroup.mem_top _) ?_
  have ht := hc t
  have he : ofMatrix k (GLHopf.pointsEquiv k k _ (cocharEval c t)) =
      Spec.mapMulEquiv (cocharEval (k := k) c t) := by simp [ofMatrix]
  rw [← he, mem_dynamicLevi_cocharOfWeights_iff] at ht
  exact fun i j hij => ht i j (hw.ne hij)

/-- No smoothness, connectedness or reductivity assumption on J. -/
theorem diagonalize_of_regular (hw : Function.Injective w)
    (hr : ∃ r : Cocharacter k J.carrier, J.cocharacter k r = cocharOfWeights k w)
    (c : Cocharacter k J.carrier) :
    ∃ g ∈ J.pointsSubgroup (baseSpec k), ∃ v : Fin n → ℤ,
      (∃ d : Cocharacter k J.carrier, J.cocharacter k d = cocharOfWeights k v) ∧
      Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) (J.cocharacter k c) = cocharOfWeights k v := by
  obtain ⟨r, hr⟩ := hr
  have ht := containsMaxTorusOf_dynamicLevi r
  rw [hr] at ht
  obtain ⟨g,hg,d,hd,he⟩ := ht.exists_conjugate_eval_mem c
  obtain ⟨v,hv⟩ := exists_weights_of_eval_regular_levi hw _ he
  exact ⟨g,hg,v,⟨d,hv⟩,hd.symm.trans hv⟩

end «GL»

end AlgebraicGeometry.GroupScheme

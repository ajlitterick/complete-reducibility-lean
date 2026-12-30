import Papers.OnRelativeCompleteReducibility.Examples.Components.CyclicMonomial

/-!
# Example 2.3 and the ambient-Levi reading of Lemma 2.7

We work inside a reductive affine group scheme with K = G. Every
R-parabolic is its own Levi and its own unique signed partner. The
period-two subgroup is maximal proper, the period-four subgroup is not.
Their intersection is an ambient R-Levi. Thus using just this intersection
condition to define opposition does not give either conclusion of Lemma 2.7.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.CyclicOpposition

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A useful degenerate case distinct from the trivial K example.
Every subgroup is relatively completely reducible for every K, although
there can be proper relative parabolics. -/
theorem all_relativeCR {n : ℕ} [NeZero n]
    (K : ClosedSubgroupScheme (Spec[k] (Coord k n)))
    (H : Subgroup (Points (Spec[k] (Coord k n)) (baseSpec k))) :
    IsRelativelyGCompletelyReducible k (Coord k n) K H :=
  fun c hc => ⟨c, rfl, hc.trans (parabolic_eq_dynamicLevi _).le⟩

/-- The group in Example 2.3, with its parabolic defined by w. -/
noncomputable abbrev P (k : Type u) [Field k] [IsAlgClosed k] (w : Fin 8 → ℤ) :=
  dynamicParabolic k (Coord k 8) (weights k w)

noncomputable abbrev whole (k : Type u) [Field k] :=
  ClosedSubgroupScheme.top (Spec[k] (Coord k 8))

lemma mem_P_iff {x : Points (Spec[k] (Coord k 8)) (baseSpec k)} {p : Params k}
    (hx : matrixOf x = GL.monomialMatrix p.1 (Equiv.addRight p.2)) (w : Fin 8 → ℤ) :
    x ∈ P k w ↔ p ∈ parabolic k w := by
  unfold P
  rw [mem_parabolic_weights_iff, hx]
  rfl

theorem P_le_iff (v w : Fin 8 → ℤ) : P k v ≤ P k w ↔ parabolic k v ⊆ parabolic k w := by
  constructor
  · intro h p hp
    obtain ⟨x, hx⟩ := exists_matrixOf (monomial_mem_matrices p.1 p.2)
    exact (mem_P_iff (p := p) hx w).mp (h ((mem_P_iff (p := p) hx v).mpr hp))
  · intro h x hx
    obtain ⟨d, r, he⟩ := exists_monomial_of_mem_matrices (matrixOf_mem x)
    exact (mem_P_iff (p := (d,r)) he w).mpr (h ((mem_P_iff (p := (d,r)) he v).mp hx))

theorem P_eq_top_iff (w : Fin 8 → ℤ) : P k w = ⊤ ↔ parabolic k w = Set.univ := by
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨x, hx⟩ := exists_matrixOf (monomial_mem_matrices p.1 p.2)
    exact (mem_P_iff (p := p) hx w).mp (h.ge (Subgroup.mem_top _))
  · intro h
    apply top_unique
    intro x _
    obtain ⟨d, r, he⟩ := exists_monomial_of_mem_matrices (matrixOf_mem x)
    exact (mem_P_iff (p := (d,r)) he w).mpr (h.symm ▸ Set.mem_univ _)

theorem P_four_lt_two : P k four < P k two := by
  have h : parabolic k four ⊂ parabolic k two := four_lt_two
  exact lt_of_le_not_ge ((P_le_iff _ _).mpr h.1) (mt (P_le_iff _ _).mp h.2)

theorem P_two_maximal : IsMaximalRelativeRParabolic k (Coord k 8) (whole k) (P k two) := by
  refine ⟨⟨isRelativeRParabolic_top_iff.mpr ⟨weights k two, rfl⟩,
    mt (P_eq_top_iff _).mp two_proper⟩, ?_⟩
  rintro Q ⟨hQ, hne⟩ _
  obtain ⟨c, rfl⟩ := isRelativeRParabolic_top_iff.mp hQ
  obtain ⟨w, rfl⟩ := exists_weights c
  exact (P_le_iff _ _).mpr (le_two_of_proper _ (mt (P_eq_top_iff _).mpr hne))

theorem maximal_iff_eq_two {Q : Subgroup (Points (Spec[k] (Coord k 8)) (baseSpec k))} :
    IsMaximalRelativeRParabolic k (Coord k 8) (whole k) Q ↔ Q = P k two := by
  constructor
  · intro h
    obtain ⟨c, he⟩ := isRelativeRParabolic_top_iff.mp h.isRelativeRParabolic
    obtain ⟨w, rfl⟩ := exists_weights c
    subst Q
    exact h.eq_of_le P_two_maximal.prop
      ((P_le_iff _ _).mpr (le_two_of_proper _ (mt (P_eq_top_iff _).mpr h.ne_top)))
  · rintro rfl
    exact P_two_maximal

theorem P_four_not_reconstructed : ¬ IsRelativeRParabolic' k (Coord k 8) (whole k) (P k four) := by
  intro h
  apply (P_four_lt_two (k := k)).not_ge
  exact h.le_iff.mpr fun _ hQ => (maximal_iff_eq_two.mp hQ.1).ge

/-- Connectedness would force the whole group into the diagonal torus.
The shift by one gives a nonzero off-diagonal entry. -/
theorem disconnected : ¬ ConnectedSpace (Spec ↧(Coord k 8)) := by
  have : Algebra.FiniteType k (Coord k 8) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (cyclicIdeal k 8))
      Ideal.Quotient.mk_surjective
  intro h
  have : (cyclicIdeal k 8).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp ((connectedSpace_spec_iff_isDomain k _).mp h)
  have hl := glTorusIdeal_le_of_cyclicIdeal_le (cyclicIdeal k 8) le_rfl
  let g := GL.monomialMatrix (1 : Fin 8 → kˣ) (Equiv.addRight 1)
  have hg := killsIdeal_matrixGroupIdeal_of_mem (show g ∈ matrices k 8 from monomial_mem_matrices _ _)
  have he : KillsIdeal k _ (glTorusIdeal k 8) (GLHopf.glPoint g) := fun a ha => hg a (hl ha)
  have hz := eq_zero_of_killsIdeal_wtTorusIdeal he (show (0 : Fin 8) ≠ 1 by decide)
  change g.val 0 1 = 0 at hz
  rw [show g.val 0 1 = 1 from by
    unfold g
    rw [GL.monomialMatrix_apply]
    simp] at hz
  exact one_ne_zero hz

/-- In the group in Example 2.3, the ambient-Levi interpretation of
opposition in the introduction fails both conclusions of Lemma 2.7.
Both parabolics are proper. Their intersection is even a Levi of the
second member. It cannot be a Levi of the first. -/
theorem lemma_2_7_counterexample (k : Type u) [Field k] [IsAlgClosed k] :
    IsReductive k (Spec[k] (Coord k 8)) ∧ (whole k).IsReductive k ∧
    ¬ ConnectedSpace (Spec ↧(Coord k 8)) ∧
    IsMaximalRelativeRParabolic k (Coord k 8) (whole k) (P k two) ∧
    IsRelativeRParabolic' k (Coord k 8) (whole k) (P k two) ∧
    IsRelativeRParabolic k (Coord k 8) (whole k) (P k four) ∧
    P k four < P k two ∧
    IsRLevi k (Coord k 8) (P k two ⊓ P k four) ∧
    IsRLeviOf k (Coord k 8) (P k two ⊓ P k four) (P k four) ∧
    ¬ IsRLeviOf k (Coord k 8) (P k two ⊓ P k four) (P k two) ∧
    ¬ IsRelativeParabolicPartner k (Coord k 8) (whole k) (P k two) (P k four) ∧
    ¬ IsMaximalRelativeRParabolic k (Coord k 8) (whole k) (P k four) ∧
    ¬ IsRelativeRParabolic' k (Coord k 8) (whole k) (P k four) := by
  have hlt := P_four_lt_two (k := k)
  have he := inf_eq_right.mpr hlt.le
  have hL := he.trans (parabolic_eq_dynamicLevi (weights k four))
  have hl : ¬ IsRLeviOf k (Coord k 8) (P k two ⊓ P k four) (P k two) := by
    rintro ⟨c, hp, hq⟩
    exact hlt.ne (he.symm.trans (hq.trans ((parabolic_eq_dynamicLevi c).symm.trans hp.symm)))
  exact ⟨cyclic_isReductive, cyclic_isReductive, disconnected, P_two_maximal,
    P_two_maximal.isRelativeRParabolic', isRelativeRParabolic_top_iff.mpr ⟨weights k four, rfl⟩,
    hlt, ⟨_, hL⟩, ⟨_, rfl, hL⟩, hl, fun h => hl h.isRLeviOf_left,
    fun h => hlt.ne (maximal_iff_eq_two.mp h), P_four_not_reconstructed⟩

/-- The intersection equation alone does not single out a second
parabolic in Bate–Martin–Röhrle, Lemma 6.11. With first member and Levi
both equal to the period-four parabolic, the period-two parabolic and
the whole group are two distinct solutions. -/
theorem nonunique_intersection (k : Type u) [Field k] [IsAlgClosed k] :
    IsReductive k (Spec[k] (Coord k 8)) ∧
    IsRLeviOf k (Coord k 8) (P k four) (P k four) ∧
    IsRParabolic k (Coord k 8) (P k two) ∧ IsRParabolic k (Coord k 8) ⊤ ∧
    P k four < P k two ∧ P k two ≠ ⊤ ∧
    P k four ⊓ P k two = P k four ∧ P k four ⊓ ⊤ = P k four :=
  ⟨cyclic_isReductive, ⟨weights k four, rfl, parabolic_eq_dynamicLevi _⟩, ⟨weights k two, rfl⟩,
    (top_isRelativeRParabolic (K := whole k)).isRParabolic,
    P_four_lt_two, P_two_maximal.ne_top, inf_eq_left.mpr P_four_lt_two.le, inf_top_eq _⟩

end AlgebraicGeometry.GroupScheme.CyclicOpposition

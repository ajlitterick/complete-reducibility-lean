import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusRepresentatives
import Papers.OnRelativeCompleteReducibility.GL.Weights.Diagonal
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import AlgGroups.Structure.Classical.GLInSp
import AlgGroups.Structure.Classical.Linear

/-!
# Comparing GL parabolics given by weights

The order of the weights detects inclusion over any nontrivial commutative
ring. Over an algebraically closed field it describes all ambient overgroups,
since those contain the diagonal torus.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section Representatives

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- A GL cocharacter with image in the standard diagonal torus is
already of diagonal weight form. -/
theorem GL.exists_cocharOfWeights_of_diagonal {n : ℕ}
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin n)))) (hc : CocharFactorsThrough (glTorusIdeal k n) c) :
    ∃ w : Fin n → ℤ, c = GL.cocharOfWeights k w := by
  let w := glWeights n
  have hw : AddSubgroup.closure (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← ClassicalRoots.sum_smul_eps v]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  let ψ := (cocharQuot (glTorusIdeal k n) c hc).comp (wtTorusEquiv k hw).symm.toBialgHom
  have hp : ∀ a : GLHopf k (Fin n), ψ (wtBialgHom k w a) = cocharAlg k c a := by
    intro a
    change cocharQuot _ _ hc ((wtTorusEquiv k hw).symm
      (wtTorusEquiv k hw (Ideal.Quotient.mk _ a))) = _
    rw [BialgEquiv.symm_apply_apply]
    exact cocharQuot_mk _ _ hc a
  have hs : ∀ i, ∃ m : ℤ, ψ (AddMonoidAlgebra.single (wtVec.{u} w i) (1 : k)) =
      AddMonoidAlgebra.single m (1 : k) := by
    intro i
    have h := (AddMonoidAlgebra.isGroupLikeElem_single_one (wtVec.{u} w i) (R := k)).map ψ
    obtain ⟨m, hm⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of.mp h
    exact ⟨m, hm.symm⟩
  choose v hv using hs
  refine ⟨v, FlagParabolics.eq_of_cocharAlg_eq ?_⟩
  apply glHopf_algHom_ext
  intro i j
  rw [← hp, cocharAlg_cocharOfWeights]
  change ψ (wtBialgHom k w (glX k _ i j)) = GLHopf.cocharBialgHom k v (glX k _ i j)
  rw [wtBialgHom_glX', GLHopf.cocharBialgHom_glX]
  split
  · exact hv _
  · exact map_zero _

/-- Every R-parabolic containing the diagonal torus has a representative
given by weights in the original coordinates. -/
theorem GL.exists_cocharOfWeights_of_le {n : ℕ}
    {P : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k))}
    (hP : IsRParabolic k (GLHopf k (Fin n)) P)
    (h : ∀ g : Matrix.GeneralLinearGroup (Fin n) k,
      (∀ i j, i ≠ j → g.val i j = 0) → GL.ofMatrix k g ∈ P) :
    ∃ w : Fin n → ℤ, P = dynamicParabolic k (GLHopf k (Fin n)) (GL.cocharOfWeights k w) := by
  have := isDomain_glHopf k n
  have hT : ∀ x, KillsIdeal k _ (glTorusIdeal k n) x → Spec.mapMulEquiv x ∈ P := by
    intro x hx
    have he : GL.ofMatrix k (GLHopf.pointsEquiv k k _ x) = Spec.mapMulEquiv x := by
      simp [GL.ofMatrix]
    rw [← he]
    exact h _ fun _ _ hij => eq_zero_of_killsIdeal_wtTorusIdeal
      (by rw [glPoint_pointsEquiv]; exact hx : KillsIdeal k _ (glTorusIdeal k n)
        (GLHopf.glPoint (GLHopf.pointsEquiv k k _ x))) hij
  obtain ⟨c, hc, he⟩ := hP.exists_cocharacter_of_maxTorus_le (isMaxTorusIdeal_glTorus k n) hT
  obtain ⟨w, rfl⟩ := GL.exists_cocharOfWeights_of_diagonal c hc
  exact ⟨w, he⟩

/-- Every diagonal torus given by spanning weights is contained in
every standard parabolic given by weights in the same coordinates. -/
theorem GL.dynamicParabolicIdeal_le_wtTorusIdeal {n : Type} [Fintype n] [DecidableEq n]
    {r : ℕ} {w : n → Fin r → ℤ} (hw : AddSubgroup.closure (Set.range w) = ⊤) (p : n → ℤ) :
    dynamicParabolicIdeal k (GLHopf k n) (GL.cocharOfWeights k p) ≤ wtTorusIdeal k w := by
  have := (isTorusIdeal_wtTorusIdeal k hw).isDomain
  refine le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_
  rw [← glPoint_pointsEquiv g] at hg ⊢
  rw [killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff]
  intro i j h
  rw [← pointsEquiv_apply_entry k, GLHopf.pointsEquiv_glPoint]
  exact eq_zero_of_killsIdeal_wtTorusIdeal hg (ne_of_apply_ne p h.ne)

end Representatives

/-- At any algebra-valued point of the multiplicative group, a weight
cocharacter is diagonal, including over finite base fields. -/
theorem GL.matrix_cocharOfWeights {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {n : Type} [Fintype n] [DecidableEq n] (f : GmHopf R →ₐ[R] S) (w : n → ℤ) :
    (GLHopf.pointsEquiv R S n (WithConv.toConv (f.comp (cocharAlg R (GL.cocharOfWeights R w))))).val =
      Matrix.diagonal fun i => f (LaurentPolynomial.T (w i)) := by
  have he : cocharAlg R (GL.cocharOfWeights R w) = (GLHopf.cocharBialgHom R w).toAlgHom := by
    apply WithConv.toConv_injective
    apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).injective
    rw [mapMulEquiv_cocharAlg]
    rfl
  rw [he]
  ext i j
  change f (GLHopf.cocharBialgHom R w (glX R n i j)) = _
  rw [GLHopf.cocharBialgHom_glX]
  by_cases h : i = j <;> simp [h]

/-- Two diagonal cocharacters commute over the universal pair of
points. This needs no assumption on the units of the base ring. -/
theorem GL.cocharOfWeights_killsLevi {R : Type u} [CommRing R]
    {n : Type} [Fintype n] [DecidableEq n] (w v : n → ℤ) :
    KillsIdeal R _ (dynamicLeviIdeal R _ (GL.cocharOfWeights R w))
      (WithConv.toConv (cocharAlg R (GL.cocharOfWeights R v))) := by
  rw [killsIdeal_levi_iff]
  let a := cocharT R (GmHopf R) (GL.cocharOfWeights R w)
  let b := convPost R (GLHopf R n) (laurentConst R (GmHopf R))
    (WithConv.toConv (cocharAlg R (GL.cocharOfWeights R v)))
  change a * b * a⁻¹ = b
  rw [mul_inv_eq_iff_eq_mul]
  apply (GLHopf.pointsEquiv R (GmHopf (GmHopf R)) n).injective
  rw [map_mul, map_mul]
  apply Units.ext
  simp only [Units.val_mul, a, b, cocharT, convPost_apply,
    GL.matrix_cocharOfWeights, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

/-- Factorisation in the field-based coordinate ring API. -/
theorem GL.weights_factor_levi {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (w v : n → ℤ) :
    CocharFactorsThrough (dynamicLeviIdeal k _ (GL.cocharOfWeights k w)) (GL.cocharOfWeights k v) :=
  GL.cocharOfWeights_killsLevi w v

namespace «GL»

section Order

variable {R : Type u} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

/-- An elementary matrix detects the order of its two weights. -/
theorem transvection_mem_parabolic_iff (w : n → ℤ) {i j : n} (hij : i ≠ j) {a : R} (ha : a ≠ 0) :
    ofMatrix R (Matrix.GeneralLinearGroup.transvection i j hij a) ∈
      dynamicParabolic R (GLHopf R n) (cocharOfWeights R w) ↔ w j ≤ w i := by
  rw [mem_dynamicParabolic_cocharOfWeights_iff]
  constructor
  · intro h
    by_contra! hl
    have hz : Matrix.transvection i j a i j = 0 := h i j hl
    simp [Matrix.transvection, Matrix.one_apply_ne hij, ha] at hz
  · intro h x y hxy
    change Matrix.transvection i j a x y = 0
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_apply_ne _ hxy.ne),
      zero_add, Matrix.single_apply]
    split
    · grind
    · rfl

/-- The analogous Levi test detects equality of the two weights. -/
theorem transvection_mem_levi_iff (w : n → ℤ) {i j : n} (hij : i ≠ j) {a : R} (ha : a ≠ 0) :
    ofMatrix R (Matrix.GeneralLinearGroup.transvection i j hij a) ∈
      dynamicLevi R (GLHopf R n) (cocharOfWeights R w) ↔ w i = w j := by
  rw [← dynamicParabolic_inter_neg, Subgroup.mem_inf, neg_cocharOfWeights,
    transvection_mem_parabolic_iff _ _ ha, transvection_mem_parabolic_iff _ _ ha,
    Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff, and_comm, le_antisymm_iff.symm]

variable [Nontrivial R]

/-- Refinement of the weak order on weights is precisely inclusion
of the corresponding GL parabolics. A single elementary matrix detects
each failed relation. -/
theorem parabolic_le_iff_weights (w v : n → ℤ) :
    dynamicParabolic R (GLHopf R n) (cocharOfWeights R w) ≤
      dynamicParabolic R (GLHopf R n) (cocharOfWeights R v) ↔
      ∀ i j, w i ≤ w j → v i ≤ v j := by
  constructor
  · intro h i j hw
    by_contra! hv
    have hji := ne_of_apply_ne v hv.ne
    exact hv.not_ge ((transvection_mem_parabolic_iff v hji (one_ne_zero (α := R))).mp
      (h ((transvection_mem_parabolic_iff w hji one_ne_zero).mpr hw)))
  · intro h x hx
    obtain ⟨g, rfl⟩ := (ofMatrix R (n := n)).surjective x
    rw [mem_dynamicParabolic_cocharOfWeights_iff] at hx ⊢
    exact fun i j hv => hx i j (lt_of_not_ge fun hw => hv.not_ge (h j i hw))

theorem parabolic_eq_top_iff_weights (w : n → ℤ) :
    dynamicParabolic R (GLHopf R n) (cocharOfWeights R w) = ⊤ ↔
      ∀ i j, w i ≤ w j := by
  have he : dynamicParabolic R (GLHopf R n) (cocharOfWeights R (fun _ => 0)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨g, rfl⟩ := (ofMatrix R (n := n)).surjective x
    simp [mem_dynamicParabolic_cocharOfWeights_iff]
  rw [eq_top_iff, ← he, parabolic_le_iff_weights]
  simp

/-- A block Levi is contained in a coordinate parabolic exactly when
the latter's weights are constant on each block of the former. -/
theorem levi_le_parabolic_iff_weights (w v : n → ℤ) :
    dynamicLevi R (GLHopf R n) (cocharOfWeights R w) ≤
      dynamicParabolic R (GLHopf R n) (cocharOfWeights R v) ↔
      ∀ i j, w i = w j → v i = v j := by
  constructor
  · intro h i j hw
    let σ := Equiv.swap i j
    let g := monomialMatrix (fun _ => (1 : Rˣ)) σ
    have hg : ofMatrix R g ∈ dynamicLevi R (GLHopf R n) (cocharOfWeights R w) := by
      apply (monomial_mem_dynamicLevi_iff _ _ _).mpr
      intro x
      rw [show σ = Equiv.swap i j from rfl, Equiv.swap_apply_def]
      split_ifs <;> grind
    simpa [σ] using ((monomial_mem_dynamicParabolic_iff v _ _).mp (h hg) i).symm
  · intro h x hx
    obtain ⟨g, rfl⟩ := (ofMatrix R (n := n)).surjective x
    rw [mem_dynamicLevi_cocharOfWeights_iff] at hx
    rw [mem_dynamicParabolic_cocharOfWeights_iff]
    exact fun i j hv => hx i j (fun hw => hv.ne (h i j hw))

/-- For coordinate Levis it suffices to test inclusion in the positive
parabolic. The order depends only on the partitions into weight spaces. -/
theorem levi_le_iff_weights (w v : n → ℤ) :
    dynamicLevi R (GLHopf R n) (cocharOfWeights R w) ≤
      dynamicLevi R (GLHopf R n) (cocharOfWeights R v) ↔
      ∀ i j, w i = w j → v i = v j := by
  refine ⟨fun h => (levi_le_parabolic_iff_weights _ _).mp
    (h.trans (dynamicLevi_le_dynamicParabolic _ _ _)), ?_⟩
  intro h x hx
  obtain ⟨g, rfl⟩ := (ofMatrix R (n := n)).surjective x
  rw [mem_dynamicLevi_cocharOfWeights_iff] at hx ⊢
  exact fun i j hv => hx i j (fun hw => hv (h i j hw))

end Order

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

theorem overgroup_of_weights {P : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k))}
    {w : Fin n → ℤ} (hP : IsRParabolic k (GLHopf k (Fin n)) P)
    (h : dynamicParabolic k (GLHopf k (Fin n)) (cocharOfWeights k w) ≤ P) :
    ∃ v : Fin n → ℤ, P = dynamicParabolic k (GLHopf k (Fin n)) (cocharOfWeights k v) ∧
      ∀ i j, w i ≤ w j → v i ≤ v j := by
  obtain ⟨v, he⟩ := exists_cocharOfWeights_of_le hP (fun g hg => h
    ((mem_dynamicParabolic_cocharOfWeights_iff k w g).mpr fun _ _ hlt =>
      hg _ _ (ne_of_apply_ne w hlt.ne)))
  exact ⟨v, he, (parabolic_le_iff_weights _ _).mp (h.trans he.le)⟩

/-- Absolute maximal proper parabolics amongst those represented by
weights in fixed coordinates are exactly the two-step ones. -/
theorem maximal_iff_two_weights (w : Fin n → ℤ) :
    IsMaximalRelativeRParabolic k (GLHopf k (Fin n)) (ClosedSubgroupScheme.top _)
      (dynamicParabolic k _ (cocharOfWeights k w)) ↔
    ∃ i j, w i < w j ∧ ∀ a, w a = w i ∨ w a = w j := by
  constructor
  · intro h
    have hn := mt (parabolic_eq_top_iff_weights w).mpr h.ne_top
    push Not at hn
    obtain ⟨j, i, hij⟩ := hn
    let v : Fin n → ℤ := fun a => if w a ≤ w i then 0 else 1
    have hv : dynamicParabolic k _ (cocharOfWeights k v) ≠ ⊤ := by
      intro he
      have hj := (parabolic_eq_top_iff_weights _).mp he j i
      simp [v, hij.not_ge] at hj
    have hle := h.le_of_ge (y := dynamicParabolic k _ (cocharOfWeights k v))
      ⟨isRelativeRParabolic_top_iff.mpr ⟨_, rfl⟩, hv⟩
      ((parabolic_le_iff_weights _ _).mpr (fun a b hab => by unfold v; split_ifs <;> omega))
    have h' := (parabolic_le_iff_weights _ _).mp hle
    refine ⟨i, j, hij, fun a => ?_⟩
    by_cases ha : w a ≤ w i
    · exact .inl (le_antisymm ha (h' i a (by simp [v, ha])))
    · exact .inr (le_antisymm (h' a j (by simp [v, ha, hij.not_ge]))
        (h' j a (by simp [v, ha, hij.not_ge])))
  · rintro ⟨i, j, hij, hw⟩
    refine ⟨⟨isRelativeRParabolic_top_iff.mpr ⟨_, rfl⟩,
      fun he => hij.not_ge ((parabolic_eq_top_iff_weights _).mp he j i)⟩, ?_⟩
    rintro P ⟨hP, hn⟩ h
    obtain ⟨v, rfl, hv⟩ := overgroup_of_weights hP.isRParabolic h
    have hne := mt (parabolic_eq_top_iff_weights v).mpr hn
    push Not at hne
    obtain ⟨b, a, hab⟩ := hne
    refine (parabolic_le_iff_weights _ _).mpr fun x y hxy => ?_
    have h₁ : w a < w b := lt_of_not_ge fun he => hab.not_ge (hv b a he)
    have h₂ : w a = w i ∧ w b = w j := by
      rcases hw a with ha|ha <;> rcases hw b with hb|hb <;> omega
    by_contra! h'
    have h₃ : w y = w i ∧ w x = w j := by
      rcases hw x with hx|hx <;> rcases hw y with hy|hy <;> omega
    exact hab.not_ge ((hv b x (by omega)).trans (hxy.trans (hv y a (by omega))))

/-- A matrix outside the parabolic has a nonzero entry crossing a
weight cut. This cut gives an explicit maximal proper overgroup
which still misses the matrix. -/
theorem reconstructed_of_weights (w : Fin n → ℤ) :
    IsRelativeRParabolic' k (GLHopf k (Fin n)) (ClosedSubgroupScheme.top _)
      (dynamicParabolic k _ (cocharOfWeights k w)) := by
  apply (IsRelativeRParabolic.isRelativeRParabolic'_iff_separates
    (isRelativeRParabolic_top_iff.mpr ⟨_, rfl⟩)).mpr
  intro x hx
  obtain ⟨g, rfl⟩ := (ofMatrix k (n := Fin n)).surjective x
  rw [mem_dynamicParabolic_cocharOfWeights_iff] at hx
  push Not at hx
  obtain ⟨i, j, hij, hne⟩ := hx
  let v : Fin n → ℤ := fun a => if w a ≤ w i then 0 else 1
  refine ⟨_, ⟨(maximal_iff_two_weights v).mpr ⟨i, j, ?_, ?_⟩,
    (parabolic_le_iff_weights _ _).mpr ?_⟩, ?_⟩
  · simp [v, hij.not_ge]
  · intro a
    unfold v
    split_ifs <;> omega
  · intro a b hab
    unfold v
    split_ifs <;> omega
  · exact fun h => hne ((mem_dynamicParabolic_cocharOfWeights_iff _ _ _).mp h i j
      (by simp [v, hij.not_ge]))

/-- A diagonal Levi given by distinct weights is completely reducible.
The representative lemma lets us keep the original coordinates. -/
theorem isGCompletelyReducible_of_injective_weights {w : Fin n → ℤ}
    (hw : Function.Injective w) :
    IsGCompletelyReducible k (GLHopf k (Fin n)) (dynamicLevi k _ (cocharOfWeights k w)) := by
  intro c hc
  obtain ⟨v, he⟩ := exists_cocharOfWeights_of_le (show IsRParabolic k _ _ from ⟨c, rfl⟩)
    (fun g hg => hc ((mem_dynamicLevi_cocharOfWeights_iff k w g).mpr fun _ _ h =>
      hg _ _ (ne_of_apply_ne _ h)))
  refine ⟨_, ⟨cocharOfWeights k v, he, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨g, rfl⟩ := (ofMatrix k (n := Fin n)).surjective x
  rw [mem_dynamicLevi_cocharOfWeights_iff] at hx ⊢
  exact fun i j hij => hx i j (hw.ne (ne_of_apply_ne v hij))

end «GL»
end AlgebraicGeometry.GroupScheme
